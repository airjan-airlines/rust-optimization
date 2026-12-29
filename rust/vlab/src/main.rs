//! vlab: every subcommand prints one JSON object on stdout and exits 0 when the check
//! completed (pass or fail); nonzero only on an internal error.
mod contract;
mod corpus;
mod extract;
mod fingerprint;
mod gen;
mod guard;
mod krate;
mod model;
mod proc;
mod purebox;
mod region;
mod stages;
mod verus;

use clap::{Parser, Subcommand};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::time::Duration;

#[derive(Parser)]
#[command(name = "vlab", about = "Verified optimizer lab: contract check, harness generation, stage runner")]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Check a paste against the input contract.
    Check { #[arg(long)] paste: PathBuf },
    /// Crate mode: snapshot rustc's erased expansion of a package (the executable code).
    CrateSnapshot {
        #[arg(long)] dir: PathBuf,
        #[arg(long)] pkg: String,
        #[arg(long)] out: PathBuf,
        #[arg(long, default_value_t = 900)] timeout: u64,
    },
    /// Crate mode: compare the erased expansion against a snapshot (only specs/proofs and
    /// items named with an allowed prefix may differ).
    CrateDiff {
        #[arg(long)] dir: PathBuf,
        #[arg(long)] pkg: String,
        #[arg(long)] baseline: PathBuf,
        #[arg(long = "allow-prefix")] allow_prefix: Vec<String>,
        #[arg(long, default_value_t = 900)] timeout: u64,
    },
    /// Crate mode: `cargo verus verify -p PKG` with vstd caching settings.
    CrateVerify {
        #[arg(long)] dir: PathBuf,
        #[arg(long)] pkg: String,
        #[arg(long, default_value_t = 900)] timeout: u64,
    },
    /// Crate mode: erased source of functions (`path::to::fn` or `Type::method`).
    CrateErased {
        #[arg(long)] dir: PathBuf,
        #[arg(long)] pkg: String,
        #[arg(long = "fn")] fns: Vec<String>,
        #[arg(long, default_value_t = 900)] timeout: u64,
    },
    /// Copy a (possibly generic, nested) function and the same-file functions it calls out of a
    /// source file, with generic parameters replaced (`--subst T=f32`).
    Extract {
        #[arg(long)] file: PathBuf,
        #[arg(long = "fn")] name: String,
        #[arg(long = "subst")] subst: Vec<String>,
    },
    /// Compare the functions of two Rust files token by token (whitespace/comments ignored).
    SameCode { #[arg(long)] a: PathBuf, #[arg(long)] b: PathBuf },
    /// Would these contracts pin every output (the check region mode applies)? `--spec` is a
    /// frozen-bound spec ({"contracts": [{"fn", "requires", "ensures"}]}); outputs come from each
    /// fn's signature in `--file` (non-unit return = `r`, `&mut` params).
    /// Every fn of the library in rustc's typed HIR, normalized (what the closure-annotation check compares).
    TypedFns { #[arg(long)] dir: PathBuf, #[arg(long)] pkg: String, #[arg(long, default_value_t = 600)] timeout: u64 },
    PinCheck {
        #[arg(long = "file")] files: Vec<PathBuf>,
        #[arg(long)] spec: PathBuf,
        #[arg(long)] float_tolerance: bool,
    },
    /// Crate mode: replace a function's body in a plain-Rust file with a candidate's body.
    CrateSplice {
        #[arg(long)] file: PathBuf,
        #[arg(long = "fn")] name: String,
        #[arg(long)] body: PathBuf,
        #[arg(long)] extra: Option<PathBuf>,
        #[arg(long)] out: PathBuf,
    },
    /// Crate mode: spec checks on a target fn (and optionally its candidate) inside verus! blocks.
    CrateSpec {
        #[arg(long)] file: PathBuf,
        #[arg(long = "fn")] target: String,
        #[arg(long)] candidate: Option<String>,
        /// Allow `requires` on the target (conditional proof: callers are not checked).
        #[arg(long, default_value_t = false)] allow_requires: bool,
        /// package dir: also check that `@` pins go through identity views
        #[arg(long)]
        pkg_dir: Option<PathBuf>,
    },
    /// Region mode: which changed fns unchanged code can observe, and whether each keeps the
    /// contract proved on the original
    RegionCheck {
        #[arg(long)]
        lifted: PathBuf,
        #[arg(long)]
        cand: PathBuf,
        #[arg(long)]
        pkg: String,
        #[arg(long)]
        pkg_dir: String,
        #[arg(long)]
        allow_requires: bool,
        /// accept float error-bound contracts `rabs(fval(o) - E) <= B` as pinning `o`
        #[arg(long)]
        float_tolerance: bool,
        #[arg(long, default_value_t = 900)]
        timeout: u64,
    },
    /// Region mode, lift phase: bans (black boxes allowed) and the entry contracts of the original
    RegionLift {
        #[arg(long)]
        lifted: PathBuf,
        #[arg(long)]
        pkg_dir: String,
        /// entry fn (`name` or `Type::name`); repeatable
        #[arg(long = "entry")]
        entries: Vec<String>,
        #[arg(long)]
        allow_requires: bool,
        /// package name: enables the check for direct atomic operations in verus! code
        #[arg(long)]
        pkg: Option<String>,
        /// accept float error-bound contracts `rabs(fval(o) - E) <= B` as pinning `o`
        #[arg(long)]
        float_tolerance: bool,
    },
    /// Region mode: write plain-Rust copies of the changed original files with the candidate's
    /// erased code spliced in
    RegionSplice {
        #[arg(long)]
        pristine: PathBuf,
        #[arg(long)]
        lifted: PathBuf,
        #[arg(long)]
        cand: PathBuf,
        #[arg(long)]
        pkg: String,
        #[arg(long)]
        pkg_dir: String,
        /// library root, relative to the package dir (e.g. src/lib.rs)
        #[arg(long)]
        lib: String,
        #[arg(long)]
        out: PathBuf,
        #[arg(long, default_value_t = 900)]
        timeout: u64,
    },
    /// Crate mode: banned constructs in a candidate snippet.
    CrateGuard {
        #[arg(long)] file: PathBuf,
        #[arg(long, default_value_t = false)] allow_unsafe: bool,
    },
    /// Generate a workspace from a paste.
    Gen {
        #[arg(long)] paste: PathBuf,
        #[arg(long)] out: PathBuf,
        /// verus (default) or kani.
        #[arg(long, default_value = "verus")] prover: String,
    },
    /// Verus mode: check and install a lifted reference (original code + specs + proofs).
    Vref { #[arg(long)] ws: PathBuf, #[arg(long)] file: PathBuf },
    /// Verus mode: verify one module of the core crate (`vref` or `candidate`).
    Verus {
        #[arg(long)] ws: PathBuf,
        #[arg(long, default_value = "candidate")] module: String,
        #[arg(long, default_value_t = 300)] timeout: u64,
        /// Z3 resource limit per function (Verus units; 10 is Verus' default).
        #[arg(long, default_value_t = 30.0)] rlimit: f64,
        #[arg(long, default_value_t = 2)] threads: u32,
    },
    /// Apply guardrails to a candidate; on success install it as candidate.rs.
    Guard { #[arg(long)] ws: PathBuf, #[arg(long)] candidate: PathBuf },
    /// Compile the candidate.
    Build { #[arg(long)] ws: PathBuf, #[arg(long, default_value_t = 300)] timeout: u64 },
    /// Differential property tests, reference vs candidate.
    Test {
        #[arg(long)] ws: PathBuf,
        #[arg(long, default_value_t = 10_000)] cases: u32,
        #[arg(long = "fn")] only: Option<String>,
        #[arg(long, default_value_t = 300)] timeout: u64,
    },
    /// Benchmark reference, best and candidate.
    Bench {
        #[arg(long)] ws: PathBuf,
        #[arg(long, default_value_t = 1024)] inputs: usize,
        #[arg(long, default_value_t = 60)] rounds: usize,
        #[arg(long, default_value_t = 5.0)] min_gain: f64,
        #[arg(long, default_value_t = 5.0)] max_regress: f64,
        #[arg(long, default_value_t = 300)] timeout: u64,
    },
    /// Kani: prove candidate == reference for one pub fn (or the reference sanity harness).
    Verify {
        #[arg(long)] ws: PathBuf,
        #[arg(long = "fn")] func: String,
        #[arg(long)] sanity: bool,
        /// Seconds per solver attempt.
        #[arg(long, default_value_t = 600)] timeout: u64,
        #[arg(long, default_value = "cadical,kissat,minisat")] solvers: String,
    },
    /// Copy candidate.rs to best.rs (after an accepted attempt).
    Promote { #[arg(long)] ws: PathBuf },
    /// Run every corpus case and report verdicts.
    CorpusTest {
        #[arg(long, default_value = "corpus")] corpus: PathBuf,
        #[arg(long, default_value = "work/corpus")] work: PathBuf,
        #[arg(long)] filter: Option<String>,
        #[arg(long)] bench: bool,
        #[arg(long, default_value_t = 600)] timeout: u64,
        /// verus (default) or kani.
        #[arg(long, default_value = "verus")] prover: String,
    },
}

fn read(p: &Path) -> Result<String, String> {
    std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))
}

fn main() {
    let cli = Cli::parse();
    let result: Result<Value, String> = (|| {
        Ok(match cli.cmd {
            Cmd::Check { paste } => {
                let r = contract::check_paste(&read(&paste)?);
                json!({
                    "ok": r.violations.is_empty(),
                    "entries": r.analysis.as_ref().map(|a| a.entries.clone()).unwrap_or_default(),
                    "violations": r.violations,
                })
            }
            Cmd::Extract { file, name, subst } => {
                let mut m = std::collections::BTreeMap::new();
                for kv in subst {
                    let (k, v) = kv.split_once('=').ok_or_else(|| format!("--subst {kv}: expected NAME=TYPE"))?;
                    m.insert(k.trim().to_string(), v.trim().to_string());
                }
                extract::extract(&read(&file)?, &name, &m)
            }
            Cmd::TypedFns { dir, pkg, timeout } => krate::typed_fns(&dir, &pkg, Duration::from_secs(timeout)).map(|m| json!(m))?,
            Cmd::PinCheck { files, spec, float_tolerance } => {
                crate::verus::FLOAT_TOLERANCE.store(float_tolerance, std::sync::atomic::Ordering::Relaxed);
                let spec: Value = serde_json::from_str(&read(&spec)?).map_err(|e| format!("spec: {e}"))?;
                let srcs: Vec<String> = files.iter().map(|f| read(f)).collect::<Result<_, _>>()?;
                extract::pin_check(&srcs, &spec)
            }
            Cmd::SameCode { a, b } => match extract::same_code(&read(&a)?, &read(&b)?) {
                Ok(()) => json!({ "ok": true }),
                Err(d) => json!({ "ok": false, "diff": d }),
            },
            Cmd::CrateSnapshot { dir, pkg, out, timeout } => krate::snapshot(&dir, &pkg, &out, Duration::from_secs(timeout)),
            Cmd::CrateDiff { dir, pkg, baseline, allow_prefix, timeout } => krate::diff(&dir, &pkg, &baseline, &allow_prefix, Duration::from_secs(timeout)),
            Cmd::CrateVerify { dir, pkg, timeout } => krate::verify(&dir, &pkg, Duration::from_secs(timeout)),
            Cmd::CrateErased { dir, pkg, fns, timeout } => krate::erased(&dir, &pkg, &fns, Duration::from_secs(timeout)),
            Cmd::CrateSplice { file, name, body, extra, out } => {
                let extra = match extra { Some(p) => Some(read(&p)?), None => None };
                krate::splice(&file, &name, &read(&body)?, extra.as_deref(), &out)
            }
            Cmd::CrateSpec { file, target, candidate, allow_requires, pkg_dir } => krate::spec(&file, &target, candidate.as_deref(), allow_requires, pkg_dir.as_deref()),
            Cmd::RegionCheck { lifted, cand, pkg, pkg_dir, allow_requires, float_tolerance, timeout } => {
                crate::verus::FLOAT_TOLERANCE.store(float_tolerance, std::sync::atomic::Ordering::Relaxed);
                region::check(&lifted, &cand, &pkg, &pkg_dir, allow_requires, Duration::from_secs(timeout))
            }
            Cmd::RegionLift { lifted, pkg_dir, entries, allow_requires, pkg, float_tolerance } => {
                crate::verus::FLOAT_TOLERANCE.store(float_tolerance, std::sync::atomic::Ordering::Relaxed);
                region::lift(&lifted, pkg.as_deref(), &pkg_dir, &entries, allow_requires)
            }
            Cmd::RegionSplice { pristine, lifted, cand, pkg, pkg_dir, lib, out, timeout } => region::splice(&pristine, &lifted, &cand, &pkg, &pkg_dir, &lib, &out, Duration::from_secs(timeout)),
            Cmd::CrateGuard { file, allow_unsafe } => krate::guard(&read(&file)?, allow_unsafe),
            Cmd::Gen { paste, out, prover } => {
                let src = read(&paste)?;
                let r = contract::check_paste(&src);
                match r.analysis {
                    None => json!({ "ok": false, "entries": [], "violations": r.violations }),
                    Some(mut an) => {
                        let files = if prover == "kani" {
                            gen::write_workspace(&out, &src, &an)
                        } else {
                            gen::write_workspace_verus(&out, &src, &mut an)
                        }
                        .map_err(|e| e.to_string())?;
                        json!({ "ok": true, "ws": out, "prover": an.prover, "entries": an.entries, "violations": [], "files": files, "verus": an.verus })
                    }
                }
            }
            Cmd::Vref { ws, file } => {
                let mut an = gen::load_analysis(&ws)?;
                let r = verus::install_vref(&ws, &read(&file)?, &an);
                if let Some(info) = r.info {
                    an.verus = Some(info);
                    gen::save_analysis(&ws, &an)?;
                }
                json!({ "ok": r.violations.is_empty(), "violations": r.violations, "verus": an.verus })
            }
            Cmd::Verus { ws, module, timeout, rlimit, threads } => {
                verus::verify(&ws, &module, &verus::VerifyOpts { timeout: Duration::from_secs(timeout), rlimit, threads })
            }
            Cmd::Guard { ws, candidate } => {
                let an = gen::load_analysis(&ws)?;
                let src = read(&candidate)?;
                let r = match (&an.prover[..], &an.verus) {
                    ("verus", Some(info)) => {
                        let g = verus::guard(&src, &an, info);
                        guard::GuardResult { violations: g.violations, module: g.module }
                    }
                    _ => guard::guard(&src, &an),
                };
                if let Some(m) = &r.module {
                    std::fs::write(ws.join("core/src/candidate.rs"), m).map_err(|e| e.to_string())?;
                }
                json!({ "ok": r.module.is_some(), "violations": r.violations })
            }
            Cmd::Build { ws, timeout } => stages::build(&ws, Duration::from_secs(timeout)),
            Cmd::Test { ws, cases, only, timeout } => stages::proptest(&ws, cases, only.as_deref(), Duration::from_secs(timeout)),
            Cmd::Bench { ws, inputs, rounds, min_gain, max_regress, timeout } => stages::bench(
                &ws,
                inputs,
                rounds,
                &stages::BenchRules { min_gain_pct: min_gain, max_regress_pct: max_regress },
                Duration::from_secs(timeout),
            ),
            Cmd::Verify { ws, func, sanity, timeout, solvers } => {
                let an = gen::load_analysis(&ws)?;
                let e = an.entries.iter().find(|e| e.name == func).ok_or_else(|| format!("no pub fn `{func}` in this workspace"))?;
                let solvers: Vec<&str> = solvers.split(',').map(|s| s.trim()).filter(|s| !s.is_empty()).collect();
                stages::verify(&ws, e, &stages::VerifyOpts { sanity, timeout: Duration::from_secs(timeout), solvers })
            }
            Cmd::Promote { ws } => {
                std::fs::copy(ws.join("core/src/candidate.rs"), ws.join("core/src/best.rs")).map_err(|e| e.to_string())?;
                json!({ "ok": true })
            }
            Cmd::CorpusTest { corpus, work, filter, bench, timeout, prover } => {
                if prover == "kani" {
                    corpus::run(&corpus, &work, filter.as_deref(), bench, Duration::from_secs(timeout))?
                } else {
                    corpus::run_verus(&corpus, &work, filter.as_deref(), bench, Duration::from_secs(timeout.min(300)))?
                }
            }
        })
    })();
    match result {
        Ok(v) => println!("{}", serde_json::to_string(&v).unwrap()),
        Err(e) => {
            println!("{}", json!({ "ok": false, "internalError": e }));
            std::process::exit(2);
        }
    }
}
