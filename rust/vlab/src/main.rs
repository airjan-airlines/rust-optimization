//! vlab: every subcommand prints one JSON object on stdout and exits 0 when the check
//! completed (pass or fail); nonzero only on an internal error.
mod contract;
mod corpus;
mod fingerprint;
mod gen;
mod guard;
mod model;
mod proc;
mod stages;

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
    /// Generate a workspace from a paste.
    Gen { #[arg(long)] paste: PathBuf, #[arg(long)] out: PathBuf },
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
            Cmd::Gen { paste, out } => {
                let src = read(&paste)?;
                let r = contract::check_paste(&src);
                match r.analysis {
                    None => json!({ "ok": false, "entries": [], "violations": r.violations }),
                    Some(an) => {
                        let files = gen::write_workspace(&out, &src, &an).map_err(|e| e.to_string())?;
                        json!({ "ok": true, "ws": out, "entries": an.entries, "violations": [], "files": files })
                    }
                }
            }
            Cmd::Guard { ws, candidate } => {
                let an = gen::load_analysis(&ws)?;
                let r = guard::guard(&read(&candidate)?, &an);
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
            Cmd::CorpusTest { corpus, work, filter, bench, timeout } => corpus::run(&corpus, &work, filter.as_deref(), bench, Duration::from_secs(timeout))?,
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
