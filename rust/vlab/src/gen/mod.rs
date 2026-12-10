//! `vlab gen`: write a fresh workspace from a paste.
pub mod kani;
pub mod runner;

use crate::model::*;
use std::fs;
use std::path::Path;

const T_WS: &str = include_str!("../../../template/Cargo.toml");
const T_CORE: &str = include_str!("../../../template/core/Cargo.toml");
const T_CORE_LIB: &str = include_str!("../../../template/core/src/lib.rs");
const T_RUNNER: &str = include_str!("../../../template/runner/Cargo.toml");
const T_RUNNER_LIB: &str = include_str!("../../../template/runner/src/lib.rs");
/// Kani-friendly models of std internals, used as `#[kani::stub]`s in string harnesses.
pub const T_MODELS: &str = include_str!("../../../template/core/kani/models.rs");
/// Differential test of every model against the real std function (`vlab models`).
const T_MODELS_TEST: &str = include_str!("../../../template/runner/src/bin/vlab_models.rs");

fn write(p: &Path, s: &str) -> std::io::Result<()> {
    if let Some(d) = p.parent() {
        fs::create_dir_all(d)?;
    }
    fs::write(p, s)
}

pub fn write_workspace(out: &Path, paste: &str, an: &Analysis) -> std::io::Result<Vec<String>> {
    let files: Vec<(&str, String)> = vec![
        ("Cargo.toml", T_WS.to_string()),
        ("paste.rs", paste.to_string()),
        ("vlab.json", serde_json::to_string_pretty(an).unwrap()),
        ("core/Cargo.toml", T_CORE.to_string()),
        ("core/src/lib.rs", T_CORE_LIB.to_string()),
        ("core/src/types.rs", an.types_rs.clone()),
        ("core/src/reference.rs", an.reference_rs.clone()),
        ("core/src/best.rs", an.reference_rs.clone()),
        ("core/src/candidate.rs", an.reference_rs.clone()),
        ("core/kani/harnesses.rs", kani::harnesses(&an.entries)),
        ("core/kani/models.rs", T_MODELS.to_string()),
        ("runner/Cargo.toml", T_RUNNER.to_string()),
        ("runner/src/lib.rs", format!("{T_RUNNER_LIB}\npub mod gen_types;\n")),
        ("runner/src/gen_types.rs", runner::gen_types(&an.entries)),
        ("runner/src/bin/vlab_models.rs", T_MODELS_TEST.to_string()),
        ("runner/src/bin/vlab_proptest.rs", runner::proptest_bin(&an.entries)),
        ("runner/src/bin/vlab_bench.rs", runner::bench_bin(&an.entries)),
        ("runner/src/bin/vlab_replay.rs", runner::replay_bin(&an.entries)),
    ];
    fs::create_dir_all(out.join("logs"))?;
    // Lemma results belong to the reference this workspace was generated from.
    let _ = fs::remove_file(out.join("logs").join("lemmas.json"));
    let mut names = vec![];
    for (rel, body) in files {
        write(&out.join(rel), &body)?;
        names.push(rel.to_string());
    }
    Ok(names)
}

/// Verus mode: the same workspace with a vstd-based core crate. `vref.rs` starts as the plain
/// original (every entry tested only) until a lifted reference is installed (`vlab vref`).
pub fn write_workspace_verus(out: &Path, paste: &str, an: &mut Analysis) -> std::io::Result<Vec<String>> {
    an.prover = "verus".into();
    let tested: Vec<String> = an.entries.iter().map(|e| e.name.clone()).collect();
    an.verus = Some(crate::verus::VerusInfo { tested_only: tested, allow_unsafe: an.reference_rs.contains("unsafe"), ..Default::default() });
    let mut names = write_workspace(out, paste, an)?;
    for p in ["core/kani/harnesses.rs", "core/kani/models.rs", "runner/src/bin/vlab_models.rs"] {
        let _ = fs::remove_file(out.join(p));
    }
    let _ = fs::remove_dir(out.join("core/kani"));
    names.retain(|n| !n.starts_with("core/kani") && n != "runner/src/bin/vlab_models.rs");
    let files: Vec<(&str, String)> = vec![
        ("core/Cargo.toml", crate::verus::core_cargo()),
        ("core/src/lib.rs", crate::verus::CORE_LIB.to_string()),
        ("core/src/types.rs", crate::verus::types_rs(an)),
        ("core/src/vref.rs", an.reference_rs.clone()),
        ("vlab.json", serde_json::to_string_pretty(an).unwrap()),
    ];
    for (rel, body) in files {
        write(&out.join(rel), &body)?;
        if !names.iter().any(|n| n == rel) {
            names.push(rel.to_string());
        }
    }
    Ok(names)
}

pub fn save_analysis(ws: &Path, an: &Analysis) -> Result<(), String> {
    fs::write(ws.join("vlab.json"), serde_json::to_string_pretty(an).unwrap()).map_err(|e| e.to_string())
}

pub fn load_analysis(ws: &Path) -> Result<Analysis, String> {
    let s = fs::read_to_string(ws.join("vlab.json")).map_err(|e| format!("{}: {e}", ws.join("vlab.json").display()))?;
    serde_json::from_str(&s).map_err(|e| e.to_string())
}
