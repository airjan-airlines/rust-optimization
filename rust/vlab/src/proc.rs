//! Subprocesses with a wall-clock timeout. Output is captured and teed line by line to our
//! stderr (the orchestrator streams it as `stage_log`). The child gets its own process group
//! so a timeout kills cargo, rustc, kani and cbmc together.
use std::io::{BufRead, BufReader};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

pub struct Output {
    pub status: Option<i32>,
    pub timed_out: bool,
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
    let t0 = Instant::now();
    let mut c = Command::new(cmd);
    c.args(args)
        .current_dir(cwd)
        .env("CARGO_TARGET_DIR", target_dir(cwd))
        .env("CARGO_TERM_COLOR", "never")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    let mut child = match c.spawn() {
        Ok(ch) => ch,
        Err(e) => {
            return Output { status: None, timed_out: false, stdout: String::new(), stderr: format!("failed to spawn {cmd}: {e}"), ms: 0 };
        }
    };
    let pid = child.id() as i32;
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
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break s.code(),
            Ok(None) => {
                if t0.elapsed() > timeout {
                    unsafe {
                        libc::kill(-pid, libc::SIGKILL);
                    }
                    let _ = child.wait();
                    timed_out = true;
                    break None;
                }
                std::thread::sleep(Duration::from_millis(25));
            }
            Err(_) => break None,
        }
    };
    for h in hs {
        let _ = h.join();
    }
    let stdout = out.lock().unwrap().clone();
    let stderr = err.lock().unwrap().clone();
    Output { status, timed_out, stdout, stderr, ms: t0.elapsed().as_millis() }
}
