//! Stage runners: build, proptest, bench, verify (Kani). Each returns a JSON value that
//! matches the event model's `StageDetail` shapes.
use crate::gen::kani::{equiv_name, sanity_name};
use crate::model::*;
use crate::proc::{run, Output};
use serde::Serialize;
use serde_json::{json, Value};
use std::path::Path;
use std::time::Duration;

fn lines_json(s: &str) -> Vec<Value> {
    s.lines().filter_map(|l| serde_json::from_str::<Value>(l).ok()).collect()
}

fn tail(s: &str, n: usize) -> String {
    let v: Vec<&str> = s.lines().collect();
    v[v.len().saturating_sub(n)..].join("\n")
}

// ---------------------------------------------------------------- build

/// Compile the runner (and so the candidate) in dev; errors are mapped to candidate.rs lines.
pub fn build(ws: &Path, timeout: Duration) -> Value {
    let o = run("cargo", &["build", "-p", "vlab_runner", "--bins", "--message-format=json"], ws, timeout, false);
    let mut errors = vec![];
    for m in lines_json(&o.stdout) {
        if m["reason"] != "compiler-message" || m["message"]["level"] != "error" {
            continue;
        }
        let msg = &m["message"];
        let span = msg["spans"].as_array().and_then(|a| a.iter().find(|s| s["is_primary"] == true).cloned()).unwrap_or(Value::Null);
        errors.push(json!({
            "file": span["file_name"],
            "line": span["line_start"],
            "msg": msg["message"],
            "rendered": msg["rendered"],
        }));
    }
    let ok = o.status == Some(0) && !o.timed_out;
    if !ok && errors.is_empty() {
        errors.push(json!({ "file": null, "line": null, "msg": if o.timed_out { "build timed out".to_string() } else { "build failed".to_string() }, "rendered": tail(&o.stderr, 40) }));
    }
    json!({ "ok": ok, "ms": o.ms as u64, "errors": errors })
}

// ---------------------------------------------------------------- proptest

pub fn proptest(ws: &Path, cases: u32, only: Option<&str>, timeout: Duration) -> Value {
    let cs = cases.to_string();
    let mut args = vec!["run", "-q", "-p", "vlab_runner", "--bin", "vlab_proptest", "--", cs.as_str()];
    if let Some(f) = only {
        args.push(f);
    }
    let o = run("cargo", &args, ws, timeout, false);
    let per_fn = lines_json(&o.stdout);
    let ok = !o.timed_out && o.status == Some(0) && per_fn.iter().all(|r| r["ok"] == true);
    let mut v = json!({ "ok": ok, "ms": o.ms as u64, "cases": cases, "perFn": per_fn });
    if o.timed_out {
        v["error"] = json!("property tests timed out (a loop in the candidate may not terminate)");
    } else if o.status != Some(0) {
        v["error"] = json!(tail(&o.stderr, 30));
    }
    v
}

// ---------------------------------------------------------------- bench

pub struct BenchRules {
    pub min_gain_pct: f64,
    pub max_regress_pct: f64,
}

pub fn bench(ws: &Path, inputs: usize, rounds: usize, rules: &BenchRules, timeout: Duration) -> Value {
    let n = inputs.to_string();
    let r = rounds.to_string();
    let o = run("cargo", &["run", "-q", "--release", "-p", "vlab_runner", "--bin", "vlab_bench", "--", &n, &r], ws, timeout, false);
    // Only functions whose reachable code changed vs best can win or regress.
    let changed: Option<std::collections::BTreeMap<String, bool>> = (|| {
        let an = crate::gen::load_analysis(ws).ok()?;
        let (best, cand) = if an.prover == "verus" {
            // Proof annotations are not code: compare what rustc actually compiles.
            let mut v = crate::verus::erased_sources(ws, &["best", "candidate"])?;
            let c = v.pop()?;
            (v.pop()?, c)
        } else {
            (std::fs::read_to_string(ws.join("core/src/best.rs")).ok()?, std::fs::read_to_string(ws.join("core/src/candidate.rs")).ok()?)
        };
        let fb = crate::fingerprint::fingerprints(&best, &an.entries)?;
        let fc = crate::fingerprint::fingerprints(&cand, &an.entries)?;
        Some(fb.iter().map(|(k, v)| (k.clone(), fc.get(k) != Some(v))).collect())
    })();
    let mut per_fn = vec![];
    let mut faster_any = false;
    let mut regress = vec![];
    let mut gains = vec![];
    for x in lines_json(&o.stdout) {
        if x["ok"] != true {
            per_fn.push(x);
            continue;
        }
        let best = x["bestNs"].as_f64().unwrap_or(0.0);
        let cand = x["candNs"].as_f64().unwrap_or(0.0);
        let gain = if best > 0.0 { (best - cand) / best * 100.0 } else { 0.0 };
        let name = x["fn"].as_str().unwrap_or("").to_string();
        let is_changed = changed.as_ref().map_or(true, |m| m.get(&name).copied().unwrap_or(true));
        if is_changed {
            if gain >= rules.min_gain_pct {
                faster_any = true;
            }
            if -gain > rules.max_regress_pct {
                regress.push(format!("{name} {:.1}% slower", -gain));
            }
            gains.push(format!("{name} {:+.1}%", gain));
        } else {
            gains.push(format!("{name} unchanged"));
        }
        let mut x = x;
        x["changed"] = json!(is_changed);
        x["ciPct"] = x["candCi"].clone();
        x["gainPct"] = json!((gain * 10.0).round() / 10.0);
        per_fn.push(x);
    }
    let ran = !o.timed_out && o.status == Some(0) && !per_fn.is_empty() && per_fn.iter().all(|x| x["ok"] == true);
    let faster = ran && faster_any && regress.is_empty();
    let reason = if !ran {
        if o.timed_out { "benchmark timed out".to_string() } else { format!("benchmark failed: {}", tail(&o.stderr, 10)) }
    } else if !regress.is_empty() {
        format!("regressed beyond {}%: {}", rules.max_regress_pct, regress.join(", "))
    } else if changed.as_ref().map_or(false, |m| m.values().all(|c| !c)) {
        "no function changed compared to the current best".to_string()
    } else if !faster_any {
        format!("no changed function improved by at least {}% ({})", rules.min_gain_pct, gains.join(", "))
    } else {
        format!("faster: {}", gains.join(", "))
    };
    json!({ "ok": faster, "ran": ran, "ms": o.ms as u64, "faster": faster, "reason": reason, "perFn": per_fn })
}

// ---------------------------------------------------------------- verify

#[derive(Serialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct Check {
    pub id: String,
    pub property: String,
    pub class: String,
    pub status: String,
    pub file: Option<String>,
    pub line: Option<u32>,
    pub function: Option<String>,
}

fn classify(id: &str, desc: &str) -> &'static str {
    let d = desc.to_lowercase();
    if id.contains(".cover.") {
        "cover"
    } else if id.contains(".unwind.") || d.contains("unwinding assertion") {
        "unwind"
    } else if d.starts_with("equiv:") || d.contains("assertion failed: r_ref == r_cand") {
        "equivalence"
    } else if d.contains("overflow") || id.contains("arithmetic_overflow") {
        "overflow"
    } else if d.contains("index out of bounds") || d.contains("out of bounds") || id.contains("pointer_dereference") || d.contains("slice") || id.contains("slice_index") {
        "bounds"
    } else if d.contains("division by zero") || d.contains("divide by zero") || d.contains("remainder") {
        "division"
    } else if d.contains("panic") || d.contains("unreachable") || d.contains("assertion") || id.contains(".assertion.") {
        "panic"
    } else {
        "other"
    }
}

pub fn parse_checks(out: &str) -> Vec<Check> {
    let mut checks = vec![];
    let mut cur: Option<Check> = None;
    for line in out.lines() {
        if let Some(rest) = line.strip_prefix("Check ") {
            if let Some(c) = cur.take() {
                checks.push(c);
            }
            if let Some((_, id)) = rest.split_once(": ") {
                cur = Some(Check { id: id.trim().into(), property: String::new(), class: String::new(), status: String::new(), file: None, line: None, function: None });
            }
            continue;
        }
        let Some(c) = cur.as_mut() else { continue };
        let l = line.trim();
        if let Some(s) = l.strip_prefix("- Status: ") {
            c.status = s.trim().into();
        } else if let Some(d) = l.strip_prefix("- Description: ") {
            c.property = d.trim().trim_matches('"').into();
        } else if let Some(loc) = l.strip_prefix("- Location: ") {
            let (path, func) = match loc.split_once(" in function ") {
                Some((p, f)) => (p, Some(f.to_string())),
                None => (loc, None),
            };
            let mut parts = path.rsplitn(3, ':');
            let _col = parts.next();
            let ln = parts.next().and_then(|x| x.parse().ok());
            c.file = parts.next().map(|s| s.to_string());
            c.line = ln;
            c.function = func;
        } else if l.is_empty() {
            if let Some(c) = cur.take() {
                checks.push(c);
            }
        }
    }
    if let Some(c) = cur.take() {
        checks.push(c);
    }
    for c in checks.iter_mut() {
        c.class = classify(&c.id, &c.property).into();
        if c.class == "unwind" && c.property.is_empty() {
            c.property = "unwinding assertion".into();
        }
    }
    checks
}

/// Checks worth showing: anything in our sources, plus every failure.
fn relevant(c: &Check) -> bool {
    if c.status == "FAILURE" || c.class == "cover" || c.class == "unwind" {
        return true;
    }
    let f = c.file.as_deref().unwrap_or("");
    let ours = ["reference.rs", "candidate.rs", "types.rs", "harnesses.rs"].iter().any(|x| f.ends_with(x));
    ours && c.class != "other" && !(c.status == "SUCCESS" && c.property == "unreachable code")
}

/// Concrete playback blocks: one per failing property, each a list of byte vectors.
pub fn parse_playback(out: &str) -> Vec<Vec<Vec<u8>>> {
    let mut blocks = vec![];
    let mut cur: Option<Vec<Vec<u8>>> = None;
    for line in out.lines() {
        let l = line.trim();
        if l.contains("concrete_vals") && l.contains("vec![") {
            cur = Some(vec![]);
            continue;
        }
        if let Some(b) = cur.as_mut() {
            if l.starts_with("];") {
                blocks.push(cur.take().unwrap());
            } else if let Some(inner) = l.strip_prefix("vec![").and_then(|x| x.strip_suffix("],").or_else(|| x.strip_suffix(']'))) {
                let bytes = inner.split(',').filter_map(|t| t.trim().parse::<u8>().ok()).collect();
                b.push(bytes);
            }
        }
    }
    blocks
}

fn kani_once(ws: &Path, harness: &str, solver: &str, timeout: Duration) -> Output {
    let harness = format!("harnesses::{harness}");
    let harness = harness.as_str();
    run(
        "cargo",
        &[
            "kani", "-p", "vlab_core", "--harness", harness, "--exact", "--solver", solver,
            // String harnesses replace std internals with the models in core/kani/models.rs.
            "-Z", "stubbing",
            "-Z", "concrete-playback", "--concrete-playback=print",
        ],
        ws,
        timeout,
        true,
    )
}

/// The candidate's reachable code for `entry` is token-identical to the reference's, so the
/// two are equivalent without running Kani (the miter would compare a function to itself).
fn identical_to_reference(ws: &Path, entry: &Entry) -> bool {
    let (Ok(r), Ok(c)) = (std::fs::read_to_string(ws.join("core/src/reference.rs")), std::fs::read_to_string(ws.join("core/src/candidate.rs"))) else {
        return false;
    };
    let one = std::slice::from_ref(entry);
    match (crate::fingerprint::fingerprints(&r, one), crate::fingerprint::fingerprints(&c, one)) {
        (Some(a), Some(b)) => a.get(&entry.name).is_some() && a.get(&entry.name) == b.get(&entry.name),
        _ => false,
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn replay(ws: &Path, f: &str, vals: &[Vec<u8>]) -> Option<Value> {
    let hexes: Vec<String> = vals.iter().map(|v| hex(v)).collect();
    let mut args: Vec<&str> = vec!["run", "-q", "-p", "vlab_runner", "--bin", "vlab_replay", "--", f];
    args.extend(hexes.iter().map(|s| s.as_str()));
    let o = run("cargo", &args, ws, Duration::from_secs(300), false);
    o.stdout.lines().find_map(|l| serde_json::from_str::<Value>(l).ok())
}

/// Run one harness, falling back through `solvers` on timeout. Returns the last solver used,
/// its output, and one record per attempt.
fn run_solvers(ws: &Path, harness: &str, solvers: &[&str], timeout: Duration) -> (String, Output, Vec<Value>) {
    let mut attempts = vec![];
    let mut last: Option<(String, Output)> = None;
    for s in solvers {
        let o = kani_once(ws, harness, s, timeout);
        let _ = std::fs::write(ws.join("logs").join(format!("kani_{harness}_{s}.log")), format!("{}\n{}", o.stdout, o.stderr));
        attempts.push(json!({ "solver": s, "timedOut": o.timed_out, "memKilled": o.mem_killed, "peakRssMb": o.peak_rss_mb, "ms": o.ms as u64 }));
        let timed_out = o.timed_out;
        // A memory kill almost always happens in CBMC's symbolic execution, before any
        // solver runs, so another solver would just repeat it.
        let mem = o.mem_killed.is_some();
        // Likewise a timeout before symbolic execution finished: the solver never started.
        let in_symex = timed_out && !o.stdout.contains("Runtime Symex");
        last = Some((s.to_string(), o));
        if !timed_out || mem || in_symex {
            break;
        }
    }
    let (s, o) = last.expect("at least one solver");
    (s, o, attempts)
}

/// Prove `lemma_<g>` (model == reference fn) once per workspace: the reference and its models
/// never change after `vlab gen`, so the result is cached in logs/lemmas.json.
fn ensure_lemma(ws: &Path, g: &str, solvers: &[&str], timeout: Duration) -> Value {
    let cache = ws.join("logs").join("lemmas.json");
    let mut all: serde_json::Map<String, Value> = std::fs::read_to_string(&cache).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default();
    if let Some(v) = all.get(g) {
        if v["verdict"] == "proved" {
            let mut v = v.clone();
            v["cached"] = json!(true);
            return v;
        }
    }
    let harness = crate::gen::kani::lemma_name(g);
    let (solver, o, attempts) = run_solvers(ws, &harness, solvers, timeout);
    let text = format!("{}\n{}", o.stdout, o.stderr);
    let verdict = if o.mem_killed.is_some() || o.timed_out {
        "timeout"
    } else if text.contains("VERIFICATION:- SUCCESSFUL") {
        "proved"
    } else if text.contains("VERIFICATION:- FAILED") {
        "counterexample"
    } else {
        "error"
    };
    let v = json!({
        "harness": harness,
        "verdict": verdict,
        "solver": solver,
        "wallMs": o.ms as u64,
        "peakRssMb": o.peak_rss_mb,
        "outOfMemory": o.mem_killed.is_some(),
        "attempts": attempts,
    });
    all.insert(g.to_string(), v.clone());
    let _ = std::fs::write(&cache, serde_json::to_string_pretty(&all).unwrap_or_default());
    v
}

pub struct VerifyOpts<'a> {
    pub sanity: bool,
    pub timeout: Duration,
    pub solvers: Vec<&'a str>,
}

pub fn verify(ws: &Path, entry: &Entry, opts: &VerifyOpts) -> Value {
    let harness = if opts.sanity { sanity_name(&entry.name) } else { equiv_name(&entry.name) };
    if !opts.sanity && identical_to_reference(ws, entry) {
        return json!({
            "harness": harness,
            "verdict": "proved",
            "identical": true,
            "reason": "every function this entry reaches is unchanged from the reference, so it is equivalent by construction (Kani not run)",
            "solver": "none",
            "solveMs": 0,
            "wallMs": 0,
            "unwind": entry.unwind,
            "attempts": [],
            "checks": [],
            "totals": { "checks": 0, "failed": 0 },
            "assumptions": entry.assumptions,
        });
    }
    let mut solvers: Vec<&str> = opts.solvers.clone();
    if let Some(s) = entry.kani_solver.as_deref() {
        solvers.retain(|x| *x != s);
        solvers.insert(0, s);
    }
    // Compositional proof: the models this harness substitutes must be proved first.
    let mut lemmas = vec![];
    for (g, m) in &entry.model_stubs {
        let l = ensure_lemma(ws, g, &solvers, opts.timeout);
        if l["verdict"] != "proved" {
            return json!({
                "harness": harness,
                "verdict": if l["outOfMemory"] == true || l["verdict"] == "timeout" { "timeout" } else { "error" },
                "reason": format!("this proof replaces `{g}` with its model `{m}`, but the lemma that they are equal was not proved ({})", l["verdict"].as_str().unwrap_or("?")),
                "solver": l["solver"].clone(),
                "solveMs": 0,
                "wallMs": l["wallMs"].clone(),
                "unwind": entry.unwind,
                "attempts": [],
                "checks": [],
                "totals": { "checks": 0, "failed": 0 },
                "assumptions": entry.assumptions,
                "lemmas": [l],
            });
        }
        lemmas.push(l);
    }
    let (solver, o, attempts) = run_solvers(ws, &harness, &solvers, opts.timeout);
    let text = format!("{}\n{}", o.stdout, o.stderr);
    let all = parse_checks(&o.stdout);
    let failed: Vec<&Check> = all.iter().filter(|c| c.status == "FAILURE").collect();
    let covers: Vec<&Check> = all.iter().filter(|c| c.class == "cover").collect();
    let cover_ok = !covers.is_empty() && covers.iter().all(|c| c.status == "SATISFIED");
    let success = text.contains("VERIFICATION:- SUCCESSFUL");
    let failed_v = text.contains("VERIFICATION:- FAILED");
    let solve_ms = text
        .lines()
        .find_map(|l| l.strip_prefix("Verification Time: ").and_then(|t| t.trim().trim_end_matches('s').parse::<f64>().ok()))
        .map(|s| (s * 1000.0) as u64)
        .unwrap_or(o.ms as u64);

    let mut verdict = if o.timed_out {
        "timeout"
    } else if success && cover_ok {
        "proved"
    } else if success {
        "vacuous"
    } else if failed_v && !failed.is_empty() {
        "counterexample"
    } else {
        "error"
    };
    let mut detail = json!({
        "harness": harness,
        "verdict": verdict,
        "solver": solver,
        "solveMs": solve_ms,
        "wallMs": o.ms as u64,
        "peakRssMb": o.peak_rss_mb,
        "assumptions": entry.assumptions,
        "unwind": entry.unwind,
        "attempts": attempts,
        "checks": all.iter().filter(|c| relevant(c)).collect::<Vec<_>>(),
        "totals": { "checks": all.len(), "failed": failed.len() },
    });
    if !lemmas.is_empty() {
        detail["lemmas"] = json!(lemmas);
    }
    if verdict == "vacuous" {
        detail["reason"] = json!("the cover check was not satisfied: @requires excludes every input, so a proof would mean nothing");
    }
    if let Some(m) = &o.mem_killed {
        detail["reason"] = json!(format!("Kani was stopped by the memory guard ({}); the formula is too large at these bounds. Try smaller @bound/@unwind values or stubs", m.trim_start_matches("memory: ")));
        detail["outOfMemory"] = json!(true);
    } else if verdict == "timeout" {
        let mut r = format!("Kani did not finish within {}s with any solver ({})", opts.timeout.as_secs(), solvers.join(", "));
        if !entry.slow_hints.is_empty() {
            r += &format!("; this code uses {}, which commonly makes SAT proofs slow", entry.slow_hints.join(", "));
        }
        detail["reason"] = json!(r);
    }
    if verdict == "error" {
        detail["reason"] = json!(tail(&text, 40));
    }
    if verdict == "counterexample" {
        let first = failed.iter().find(|c| c.class != "cover").copied().or(failed.first().copied());
        let failed_prop = first.map(|c| c.property.clone()).unwrap_or_default();
        let blocks = parse_playback(&text);
        let mut chosen: Option<Value> = None;
        for b in &blocks {
            if let Some(r) = replay(ws, &entry.name, b) {
                let interesting = r["differs"] == true || r["got"].as_str().map_or(false, |g| g.starts_with("panic")) || r["expected"].as_str().map_or(false, |g| g.starts_with("panic"));
                if chosen.is_none() || interesting {
                    let mut r = r;
                    r["failedProperty"] = json!(if failed_prop.is_empty() { r["failedProperty"].as_str().unwrap_or("").to_string() } else { failed_prop.clone() });
                    r["class"] = json!(first.map(|c| c.class.clone()).unwrap_or_default());
                    r["line"] = json!(first.and_then(|c| c.line));
                    r["file"] = json!(first.and_then(|c| c.file.clone()));
                    r["rawValues"] = json!(b.iter().map(|v| hex(v)).collect::<Vec<_>>());
                    chosen = Some(r);
                    if interesting {
                        break;
                    }
                }
            }
        }
        match chosen {
            Some(c) => detail["counterexample"] = c,
            None => {
                detail["counterexample"] = json!({ "input": "(no concrete playback produced)", "expected": "", "got": "", "failedProperty": failed_prop });
            }
        }
        // Unwinding failures: say so plainly.
        if failed.iter().any(|c| c.class == "unwind") {
            detail["reason"] = json!(format!("a loop ran past the unwind bound of {} iterations", entry.unwind));
        }
        verdict = "counterexample";
        detail["verdict"] = json!(verdict);
    }
    detail
}
