//! Subprocesses with a wall-clock timeout and a memory cap. Output is captured and teed line
//! by line to our stderr (the orchestrator streams it as `stage_log`). The child gets its own
//! process group so a kill reaches cargo, rustc, kani and cbmc together.
//!
//! Safety net (CBMC can eat all RAM before the SAT solver even starts):
//! - every second the total RSS of the child's tree (its process group plus every descendant)
//!   is checked against `VLAB_RSS_CAP_MB` (default 6144), and system free memory
//!   (`kern.memorystatus_level`, macOS) against `VLAB_MIN_FREE_PCT` (default 10);
//! - a kill sends SIGKILL to the group *and* to every descendant pid, repeated until none
//!   remain; the same sweep runs after a normal exit, so no solver is ever orphaned;
//! - SIGINT / SIGTERM / SIGHUP to vlab itself kill the current child group before exiting.
use std::io::{BufRead, BufReader};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{Arc, Mutex, Once};
use std::time::{Duration, Instant};

pub struct Output {
    pub status: Option<i32>,
    /// True for any kill by us (wall clock or memory); `mem_killed` says which.
    pub timed_out: bool,
    /// `Some("memory: ...")` when the memory guard (not the clock) killed the child.
    pub mem_killed: Option<String>,
    /// Peak total RSS of the child's process tree, sampled every second.
    pub peak_rss_mb: u64,
    pub stdout: String,
    pub stderr: String,
    pub ms: u128,
}

pub fn target_dir(ws: &Path) -> std::path::PathBuf {
    if let Ok(t) = std::env::var("CARGO_TARGET_DIR") {
        return t.into();
    }
    // Shared across workspaces under the same parent, so dependencies compile once.
    ws.parent().unwrap_or(ws).join(".vlab-target")
}

pub fn run(cmd: &str, args: &[&str], cwd: &Path, timeout: Duration, tee: bool) -> Output {
    run_env(cmd, args, cwd, timeout, tee, &[])
}

/// `run` with extra environment variables.
pub fn run_env(cmd: &str, args: &[&str], cwd: &Path, timeout: Duration, tee: bool, env: &[(&str, &str)]) -> Output {
    let t0 = Instant::now();
    let mut c = Command::new(cmd);
    c.envs(env.iter().copied());
    c.args(args)
        .current_dir(cwd)
        .env("CARGO_TARGET_DIR", target_dir(cwd))
        .env("CARGO_TERM_COLOR", "never")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    install_signal_handlers();
    let mut child = match c.spawn() {
        Ok(ch) => ch,
        Err(e) => {
            return Output {
                status: None,
                timed_out: false,
                mem_killed: None,
                peak_rss_mb: 0,
                stdout: String::new(),
                stderr: format!("failed to spawn {cmd}: {e}"),
                ms: 0,
            };
        }
    };
    let pid = child.id() as i32;
    CURRENT_PGID.store(pid, Ordering::SeqCst);
    let out = Arc::new(Mutex::new(String::new()));
    let err = Arc::new(Mutex::new(String::new()));
    let mut hs = vec![];
    for (pipe, buf) in [
        (child.stdout.take().map(|p| Box::new(p) as Box<dyn std::io::Read + Send>), out.clone()),
        (child.stderr.take().map(|p| Box::new(p) as Box<dyn std::io::Read + Send>), err.clone()),
    ] {
        if let Some(p) = pipe {
            hs.push(std::thread::spawn(move || {
                for line in BufReader::new(p).lines().map_while(Result::ok) {
                    if tee {
                        eprintln!("{line}");
                    }
                    let mut b = buf.lock().unwrap();
                    b.push_str(&line);
                    b.push('\n');
                }
            }));
        }
    }
    let mut timed_out = false;
    let mut mem_killed = None;
    let mut peak_kb = 0u64;
    let cap_kb = env_u64("VLAB_RSS_CAP_MB", 6144) * 1024;
    let min_free = env_u64("VLAB_MIN_FREE_PCT", 10);
    let mut last_poll = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s.code(),
            Ok(None) => {
                let mut kill_why: Option<String> = None;
                if t0.elapsed() > timeout {
                    kill_why = Some("timeout".into());
                } else if last_poll.elapsed() >= Duration::from_secs(1) {
                    last_poll = Instant::now();
                    let rss: u64 = tree(pid).iter().map(|p| p.rss_kb).sum();
                    peak_kb = peak_kb.max(rss);
                    if rss > cap_kb {
                        kill_why = Some(format!("memory: process tree used {} MB, over the {} MB cap", rss / 1024, cap_kb / 1024));
                    } else if let Some(f) = free_pct() {
                        if f < min_free {
                            kill_why = Some(format!("memory: system free memory fell to {f}% (minimum {min_free}%)"));
                        }
                    }
                }
                if let Some(why) = kill_why {
                    eprintln!("[vlab] killing the {cmd} process tree: {why}");
                    kill_tree(pid);
                    let _ = child.wait();
                    timed_out = true;
                    if why.starts_with("memory") {
                        mem_killed = Some(why);
                    }
                    break None;
                }
                std::thread::sleep(Duration::from_millis(25));
            }
            Err(_) => break None,
        }
    };
    // Sweep stragglers even after a normal exit (a tool may leave a solver running). The
    // child is reaped now, so only its process group is safe to target: a group id cannot be
    // reused while any member lives, but the bare pid could already belong to someone else.
    kill_group_only(pid);
    CURRENT_PGID.store(0, Ordering::SeqCst);
    for h in hs {
        let _ = h.join();
    }
    let stdout = out.lock().unwrap().clone();
    let stderr = err.lock().unwrap().clone();
    Output { status, timed_out, mem_killed, peak_rss_mb: peak_kb / 1024, stdout, stderr, ms: t0.elapsed().as_millis() }
}

fn env_u64(k: &str, d: u64) -> u64 {
    std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

struct Proc {
    pid: i32,
    rss_kb: u64,
}

/// Every live process in group `pgid` or descended from pid `pgid` (zombies skipped).
fn tree(pgid: i32) -> Vec<Proc> {
    let Ok(o) = Command::new("ps").args(["-axo", "pid=,ppid=,pgid=,rss=,stat="]).stdin(Stdio::null()).output() else {
        return vec![];
    };
    let rows: Vec<(i32, i32, i32, u64)> = String::from_utf8_lossy(&o.stdout)
        .lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            if f.len() < 5 || f[4].starts_with('Z') {
                return None;
            }
            Some((f[0].parse().ok()?, f[1].parse().ok()?, f[2].parse().ok()?, f[3].parse().ok()?))
        })
        .collect();
    let mut keep: std::collections::BTreeSet<i32> = rows.iter().filter(|r| r.2 == pgid).map(|r| r.0).collect();
    keep.insert(pgid);
    loop {
        let before = keep.len();
        for r in &rows {
            if keep.contains(&r.1) {
                keep.insert(r.0);
            }
        }
        if keep.len() == before {
            break;
        }
    }
    let me = std::process::id() as i32;
    rows.iter().filter(|r| keep.contains(&r.0) && r.0 != me).map(|r| Proc { pid: r.0, rss_kb: r.3 }).collect()
}

fn free_pct() -> Option<u64> {
    let o = Command::new("sysctl").args(["-n", "kern.memorystatus_level"]).stdin(Stdio::null()).output().ok()?;
    String::from_utf8_lossy(&o.stdout).trim().parse().ok()
}

/// SIGKILL the group and every descendant, until nothing is left (bounded retries).
/// Only call while the root child is still unreaped (its pid cannot have been reused).
pub fn kill_tree(pgid: i32) {
    for _ in 0..10 {
        unsafe {
            libc::kill(-pgid, libc::SIGKILL);
        }
        let left = tree(pgid);
        if left.is_empty() {
            return;
        }
        for p in left {
            unsafe {
                libc::kill(p.pid, libc::SIGKILL);
            }
        }
        std::thread::sleep(Duration::from_millis(200));
    }
}

fn kill_group_only(pgid: i32) {
    unsafe {
        libc::kill(-pgid, libc::SIGKILL);
    }
}

static CURRENT_PGID: AtomicI32 = AtomicI32::new(0);
static HANDLERS: Once = Once::new();

extern "C" fn on_signal(sig: libc::c_int) {
    // Async-signal-safe: kill(2) and _exit(2) only.
    let g = CURRENT_PGID.load(Ordering::SeqCst);
    if g > 0 {
        unsafe {
            libc::kill(-g, libc::SIGKILL);
        }
    }
    unsafe {
        libc::_exit(128 + sig);
    }
}

fn install_signal_handlers() {
    HANDLERS.call_once(|| unsafe {
        for s in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
            libc::signal(s, on_signal as extern "C" fn(libc::c_int) as libc::sighandler_t);
        }
    });
}
