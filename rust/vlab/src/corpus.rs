//! `vlab corpus-test`: every known_good must PROVE, every known_bad must FAIL at some stage,
//! every `_invalid` paste must be rejected, every `_bad_reference` must fail the sanity proof.
use crate::{contract, gen, guard, stages};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

fn rs_files(dir: &Path) -> Vec<std::path::PathBuf> {
    let mut v: Vec<_> = fs::read_dir(dir)
        .map(|r| r.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| p.extension().map_or(false, |x| x == "rs")).collect())
        .unwrap_or_default();
    v.sort();
    v
}

/// Run one candidate through guard -> build -> proptest -> [bench] -> kani per fn.
/// Returns (caught_at_stage or "proved", details).
fn pipeline(ws: &Path, an: &crate::model::Analysis, src: &str, bench: bool, timeout: Duration, tested_only: &[String]) -> (String, Value) {
    let g = guard::guard(src, an);
    let Some(m) = g.module else { return ("guard".into(), json!(g.violations)) };
    fs::write(ws.join("core/src/candidate.rs"), m).unwrap();
    let b = stages::build(ws, Duration::from_secs(300));
    if b["ok"] != true {
        return ("compile".into(), b["errors"].clone());
    }
    let t = stages::proptest(ws, 10_000, None, Duration::from_secs(300));
    if t["ok"] != true {
        let cex = t["perFn"].as_array().and_then(|a| a.iter().find(|x| x["ok"] != true).cloned()).unwrap_or(t.clone());
        return ("proptest".into(), cex);
    }
    if bench {
        let r = stages::bench(ws, 1024, 30, &stages::BenchRules { min_gain_pct: 0.0, max_regress_pct: 1000.0 }, Duration::from_secs(300));
        eprintln!("    bench: {}", r["reason"]);
    }
    let mut kani = vec![];
    for e in &an.entries {
        if tested_only.contains(&e.name) {
            kani.push(json!({ "fn": e.name, "verdict": "skipped" }));
            continue;
        }
        let d = stages::verify(ws, e, &stages::VerifyOpts { sanity: false, timeout, solvers: vec!["cadical", "kissat"] });
        let verdict = d["verdict"].as_str().unwrap_or("error").to_string();
        let ms = d["solveMs"].clone();
        kani.push(json!({ "fn": e.name, "verdict": verdict, "solveMs": ms }));
        if verdict != "proved" {
            return (format!("kani:{verdict}"), json!({ "fn": e.name, "detail": d }));
        }
    }
    ("proved".into(), json!(kani))
}

pub fn run(corpus: &Path, work: &Path, filter: Option<&str>, bench: bool, timeout: Duration) -> Result<Value, String> {
    let mut rows = vec![];
    let mut all_ok = true;
    let mut cases: Vec<_> = fs::read_dir(corpus).map_err(|e| e.to_string())?.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| p.is_dir()).collect();
    cases.sort();
    let mut row = |case: &str, file: &str, expect: &str, got: &str, ok: bool, ms: u128, detail: Value| {
        eprintln!("{:<5} {:<14} {:<28} expect {:<10} got {:<22} {:>7} ms", if ok { "PASS" } else { "FAIL" }, case, file, expect, got, ms);
        rows.push(json!({ "case": case, "file": file, "expect": expect, "got": got, "ok": ok, "ms": ms as u64, "detail": detail }));
    };
    for dir in &cases {
        let case = dir.file_name().unwrap().to_string_lossy().to_string();
        if let Some(f) = filter {
            if !case.contains(f) {
                continue;
            }
        }
        if case == "_invalid" {
            for p in rs_files(dir) {
                let t0 = Instant::now();
                let r = contract::check_paste(&fs::read_to_string(&p).unwrap());
                let ok = !r.violations.is_empty();
                all_ok &= ok;
                let rules: Vec<String> = r.violations.iter().map(|v| v.rule.clone()).collect();
                row(&case, &p.file_name().unwrap().to_string_lossy(), "rejected", &rules.join(","), ok, t0.elapsed().as_millis(), json!(r.violations));
            }
            continue;
        }
        if case == "_bad_reference" {
            for p in rs_files(dir) {
                let t0 = Instant::now();
                let src = fs::read_to_string(&p).unwrap();
                let name = p.file_stem().unwrap().to_string_lossy().to_string();
                let r = contract::check_paste(&src);
                let Some(an) = r.analysis else {
                    all_ok = false;
                    row(&case, &name, "sanity-fail", "contract-rejected", false, t0.elapsed().as_millis(), json!(r.violations));
                    continue;
                };
                let ws = work.join(format!("_bad_reference_{name}"));
                gen::write_workspace(&ws, &src, &an).map_err(|e| e.to_string())?;
                let mut caught = None;
                for e in &an.entries {
                    let d = stages::verify(&ws, e, &stages::VerifyOpts { sanity: true, timeout, solvers: vec!["cadical"] });
                    if d["verdict"] != "proved" {
                        caught = Some((format!("sanity:{}", d["verdict"].as_str().unwrap_or("")), d));
                        break;
                    }
                }
                let ok = caught.is_some();
                all_ok &= ok;
                let (got, d) = caught.unwrap_or(("sanity:proved".into(), Value::Null));
                row(&case, &name, "sanity-fail", &got, ok, t0.elapsed().as_millis(), d);
            }
            continue;
        }
        // A regular case.
        let t0 = Instant::now();
        let src = fs::read_to_string(dir.join("reference.rs")).map_err(|e| format!("{case}: {e}"))?;
        let r = contract::check_paste(&src);
        let Some(an) = r.analysis else {
            all_ok = false;
            row(&case, "reference.rs", "valid", "contract-rejected", false, t0.elapsed().as_millis(), json!(r.violations));
            continue;
        };
        let ws = work.join(&case);
        gen::write_workspace(&ws, &src, &an).map_err(|e| e.to_string())?;
        // meta.toml `tested_only = [...]`: functions whose reference proof is known to be out
        // of Kani's reach at their bounds; like the orchestrator, they rely on property tests.
        let tested_only: Vec<String> = fs::read_to_string(dir.join("meta.toml"))
            .ok()
            .and_then(|t| t.parse::<toml::Table>().ok())
            .and_then(|t| t.get("tested_only").and_then(|v| v.as_array()).map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect()))
            .unwrap_or_default();
        let mut sanity_ok = true;
        let mut times = vec![];
        for e in &an.entries {
            if tested_only.contains(&e.name) {
                times.push(json!({ "fn": e.name, "verdict": "skipped" }));
                continue;
            }
            let d = stages::verify(&ws, e, &stages::VerifyOpts { sanity: true, timeout, solvers: vec!["cadical", "kissat"] });
            times.push(json!({ "fn": e.name, "verdict": d["verdict"], "solveMs": d["solveMs"] }));
            if d["verdict"] != "proved" {
                sanity_ok = false;
            }
        }
        all_ok &= sanity_ok;
        row(&case, "reference.rs (sanity)", "proved", if sanity_ok { "proved" } else { "failed" }, sanity_ok, t0.elapsed().as_millis(), json!(times));
        if !sanity_ok {
            continue;
        }
        for (sub, expect_good) in [("known_good", true), ("known_bad", false)] {
            for p in rs_files(&dir.join(sub)) {
                let t0 = Instant::now();
                let src = fs::read_to_string(&p).unwrap();
                let (got, detail) = pipeline(&ws, &an, &src, bench && expect_good, timeout, &tested_only);
                let ok = if expect_good { got == "proved" } else { got != "proved" && got != "guard" && got != "compile" && !got.starts_with("kani:error") && !got.starts_with("kani:timeout") };
                all_ok &= ok;
                let fname = format!("{sub}/{}", p.file_name().unwrap().to_string_lossy());
                row(&case, &fname, if expect_good { "proved" } else { "fail" }, &got, ok, t0.elapsed().as_millis(), detail);
            }
        }
    }
    Ok(json!({ "ok": all_ok, "rows": rows }))
}

// ---------------------------------------------------------------- Verus mode

fn verus_pipeline(ws: &Path, an: &crate::model::Analysis, src: &str, bench: bool, timeout: Duration) -> (String, Value) {
    let info = an.verus.clone().unwrap_or_default();
    let g = crate::verus::guard(src, an, &info);
    let Some(m) = g.module else { return ("guard".into(), json!(g.violations)) };
    fs::write(ws.join("core/src/candidate.rs"), m).unwrap();
    let b = stages::build(ws, Duration::from_secs(600));
    if b["ok"] != true {
        return ("compile".into(), b["errors"].clone());
    }
    let t = stages::proptest(ws, 10_000, None, Duration::from_secs(300));
    if t["ok"] != true {
        let cex = t["perFn"].as_array().and_then(|a| a.iter().find(|x| x["ok"] != true).cloned()).unwrap_or(t.clone());
        return ("proptest".into(), cex);
    }
    if bench {
        let r = stages::bench(ws, 1024, 30, &stages::BenchRules { min_gain_pct: 0.0, max_regress_pct: 1000.0 }, Duration::from_secs(300));
        eprintln!("    bench: {}", r["reason"]);
    }
    let d = crate::verus::verify(ws, "candidate", &crate::verus::VerifyOpts { timeout, rlimit: 30.0, threads: 2 });
    let verdict = d["verdict"].as_str().unwrap_or("error").to_string();
    if verdict != "proved" {
        return (format!("verus:{verdict}"), json!({ "failedFns": d["failedFns"], "wallMs": d["wallMs"], "messages": d["messages"] }));
    }
    ("proved".into(), json!({ "verified": d["verified"], "wallMs": d["wallMs"] }))
}

/// Verus corpus: for every case with `verus/vref.rs`: the lifted reference installs and verifies;
/// every `verus/known_good` is proved; every `verus/known_bad` fails at tests or at Verus (not at
/// guard/compile); every `verus/bad_vref` (cheating lifted references) is rejected.
pub fn run_verus(corpus: &Path, work: &Path, filter: Option<&str>, bench: bool, timeout: Duration) -> Result<Value, String> {
    let mut rows = vec![];
    let mut all_ok = true;
    let mut cases: Vec<_> = fs::read_dir(corpus).map_err(|e| e.to_string())?.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| p.is_dir()).collect();
    cases.sort();
    let mut row = |case: &str, file: &str, expect: &str, got: &str, ok: bool, ms: u128, detail: Value| {
        eprintln!("{:<5} {:<14} {:<34} expect {:<10} got {:<22} {:>7} ms", if ok { "PASS" } else { "FAIL" }, case, file, expect, got, ms);
        rows.push(json!({ "case": case, "file": file, "expect": expect, "got": got, "ok": ok, "ms": ms as u64, "detail": detail }));
    };
    let vopts = crate::verus::VerifyOpts { timeout, rlimit: 30.0, threads: 2 };
    for dir in &cases {
        let case = dir.file_name().unwrap().to_string_lossy().to_string();
        if filter.map_or(false, |f| !case.contains(f)) {
            continue;
        }
        if case == "_invalid" {
            for p in rs_files(dir) {
                let t0 = Instant::now();
                let r = contract::check_paste(&fs::read_to_string(&p).unwrap());
                let ok = !r.violations.is_empty();
                all_ok &= ok;
                let rules: Vec<String> = r.violations.iter().map(|v| v.rule.clone()).collect();
                row(&case, &p.file_name().unwrap().to_string_lossy(), "rejected", &rules.join(","), ok, t0.elapsed().as_millis(), json!(r.violations));
            }
            continue;
        }
        let vref_path = dir.join("verus/vref.rs");
        if !vref_path.exists() {
            continue;
        }
        let t0 = Instant::now();
        let src = fs::read_to_string(dir.join("reference.rs")).map_err(|e| format!("{case}: {e}"))?;
        let r = contract::check_paste(&src);
        let Some(mut an) = r.analysis else {
            all_ok = false;
            row(&case, "reference.rs", "valid", "contract-rejected", false, t0.elapsed().as_millis(), json!(r.violations));
            continue;
        };
        let ws = work.join(format!("verus_{case}"));
        let _ = fs::remove_dir_all(&ws);
        gen::write_workspace_verus(&ws, &src, &mut an).map_err(|e| e.to_string())?;
        // cheating lifted references first (each must be rejected), then the real one
        for p in rs_files(&dir.join("verus/bad_vref")) {
            let t0 = Instant::now();
            let vr = crate::verus::install_vref(&ws, &fs::read_to_string(&p).unwrap(), &an);
            let (got, detail) = if !vr.violations.is_empty() {
                (format!("rejected:{}", vr.violations[0].rule), json!(vr.violations))
            } else {
                let d = crate::verus::verify(&ws, "vref", &vopts);
                (format!("verus:{}", d["verdict"].as_str().unwrap_or("")), json!({ "failedFns": d["failedFns"] }))
            };
            let ok = got != "verus:proved";
            all_ok &= ok;
            row(&case, &format!("bad_vref/{}", p.file_name().unwrap().to_string_lossy()), "rejected", &got, ok, t0.elapsed().as_millis(), detail);
        }
        let t0 = Instant::now();
        let vr = crate::verus::install_vref(&ws, &fs::read_to_string(&vref_path).unwrap(), &an);
        let Some(info) = vr.info else {
            all_ok = false;
            row(&case, "verus/vref.rs", "proved", "rejected", false, t0.elapsed().as_millis(), json!(vr.violations));
            continue;
        };
        an.verus = Some(info.clone());
        gen::save_analysis(&ws, &an)?;
        let d = crate::verus::verify(&ws, "vref", &vopts);
        let ok = d["verdict"] == "proved";
        all_ok &= ok;
        row(&case, "verus/vref.rs", "proved", &format!("{} ({} proved, {} tested)", d["verdict"].as_str().unwrap_or(""), info.proved.len(), info.tested_only.len()), ok, t0.elapsed().as_millis(), json!({ "proved": info.proved, "testedOnly": info.tested_only, "wallMs": d["wallMs"] }));
        if !ok {
            continue;
        }
        for (sub, expect_good) in [("known_good", true), ("known_bad", false)] {
            for p in rs_files(&dir.join("verus").join(sub)) {
                let t0 = Instant::now();
                let src = fs::read_to_string(&p).unwrap();
                let (got, detail) = verus_pipeline(&ws, &an, &src, bench && expect_good, timeout);
                let ok = if expect_good { got == "proved" } else { got == "proptest" || got == "verus:failed" };
                all_ok &= ok;
                row(&case, &format!("verus/{sub}/{}", p.file_name().unwrap().to_string_lossy()), if expect_good { "proved" } else { "fail" }, &got, ok, t0.elapsed().as_millis(), detail);
            }
        }
    }
    Ok(json!({ "ok": all_ok, "rows": rows, "prover": "verus" }))
}
