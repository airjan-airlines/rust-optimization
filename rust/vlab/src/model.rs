//! Shared data model: parameter types, entry specs, violations, workspace analysis.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A value type that can be built symbolically (Kani), randomly (bench) and by proptest.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(tag = "k", rename_all = "camelCase")]
pub enum Ty {
    Bool,
    Int { name: String },
    Array { elem: Box<Ty>, len: usize },
    Tuple { elems: Vec<Ty> },
    /// Owned `String` (only inside struct parameters): ASCII, at most `bound` bytes in proofs.
    Str { bound: usize },
    /// `Option<T>` (only inside struct parameters).
    Opt { inner: Box<Ty> },
    /// A struct defined in the paste, built field by field (only behind `&`).
    Struct { name: String, fields: Vec<(String, Ty)> },
}

impl Ty {
    pub fn rust(&self) -> String {
        match self {
            Ty::Bool => "bool".into(),
            Ty::Int { name } => name.clone(),
            Ty::Array { elem, len } => format!("[{}; {}]", elem.rust(), len),
            Ty::Tuple { elems } => {
                if elems.len() == 1 {
                    format!("({},)", elems[0].rust())
                } else {
                    format!("({})", elems.iter().map(|e| e.rust()).collect::<Vec<_>>().join(", "))
                }
            }
            Ty::Str { .. } => "String".into(),
            Ty::Opt { inner } => format!("Option<{}>", inner.rust()),
            Ty::Struct { name, .. } => name.clone(),
        }
    }
    pub fn is_wide(&self) -> bool {
        match self {
            Ty::Int { name } => name.contains("128"),
            Ty::Array { elem, .. } => elem.is_wide(),
            Ty::Tuple { elems } => elems.iter().any(|e| e.is_wide()),
            Ty::Bool | Ty::Str { .. } => false,
            Ty::Opt { inner } => inner.is_wide(),
            Ty::Struct { fields, .. } => fields.iter().any(|f| f.1.is_wide()),
        }
    }
    /// Contains a string anywhere (needs the string models / ASCII assumption).
    pub fn has_str(&self) -> bool {
        match self {
            Ty::Str { .. } => true,
            Ty::Array { elem, .. } => elem.has_str(),
            Ty::Tuple { elems } => elems.iter().any(|e| e.has_str()),
            Ty::Opt { inner } => inner.has_str(),
            Ty::Struct { fields, .. } => fields.iter().any(|f| f.1.has_str()),
            _ => false,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(tag = "k", rename_all = "camelCase")]
pub enum ParamKind {
    /// `T` passed by value (ints, bool, arrays, tuples; all `Copy`).
    Value { ty: Ty },
    /// `&[T; N]`
    RefArray { elem: Ty, len: usize },
    /// `&[T]` with `@bound`
    Slice { elem: Ty, bound: usize },
    /// `&mut [T]` with `@bound`
    MutSlice { elem: Ty, bound: usize },
    /// `&mut [T; N]`
    MutArray { elem: Ty, len: usize },
    /// `&str` with `@bound s N`: ASCII, 0..=N bytes in proofs.
    Str { bound: usize },
    /// `&[&str]` with `@bound v L E`: 0..=L strings of 0..=E ASCII bytes each.
    StrSlice { bound: usize, elem_bound: usize },
    /// `&T` for a struct `T` defined in the paste.
    Ref { ty: Ty },
}

impl ParamKind {
    pub fn is_mut(&self) -> bool {
        matches!(self, ParamKind::MutSlice { .. } | ParamKind::MutArray { .. })
    }
    pub fn is_slice(&self) -> bool {
        matches!(self, ParamKind::Slice { .. } | ParamKind::MutSlice { .. })
    }
    /// Uses strings (string generators, models and the ASCII assumption apply).
    pub fn has_str(&self) -> bool {
        match self {
            ParamKind::Str { .. } | ParamKind::StrSlice { .. } => true,
            ParamKind::Ref { ty } => ty.has_str(),
            _ => false,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Param {
    pub name: String,
    pub kind: ParamKind,
    /// Normalized token string of the declared type, for signature comparison.
    pub ty_src: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct BenchInput {
    pub name: String,
    pub expr: String,
}

/// One `pub fn` entry point. Serialized fields match the `EntrySpec` event type.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Entry {
    pub name: String,
    pub signature: String,
    pub bounds: BTreeMap<String, usize>,
    pub requires: Vec<String>,
    pub unwind: u32,
    pub params: Vec<Param>,
    pub ret_src: String,
    pub benches: Vec<BenchInput>,
    pub line: usize,
    /// Solver-hostile features (u128, division, non-constant multiplication) for timeout hints.
    pub slow_hints: Vec<String>,
    /// `@example <param> "<literal>"`: realistic seeds for string generators (tests, bench).
    #[serde(default)]
    pub examples: BTreeMap<String, Vec<String>>,
    /// What a proof of this entry assumes about its inputs, in plain words.
    #[serde(default)]
    pub assumptions: Vec<String>,
    /// Per-entry Kani options (`@kani <flag>`), e.g. a solver choice.
    #[serde(default)]
    pub kani_solver: Option<String>,
    /// A private fn of the paste marked `/// @model_of <this entry>`: a simpler, Kani-friendly
    /// version that a `lemma_<name>` harness proves equal to this entry.
    #[serde(default)]
    pub model: Option<String>,
    /// (entry, model) pairs for modelled entries this entry reaches: in this entry's harnesses
    /// the reference's copy of `entry` is replaced by `model` (compositional proof).
    #[serde(default)]
    pub model_stubs: Vec<(String, String)>,
}

impl Entry {
    pub fn uses_strings(&self) -> bool {
        self.params.iter().any(|p| p.kind.has_str())
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Violation {
    pub rule: String,
    pub line: usize,
    pub msg: String,
}

impl Violation {
    pub fn new(rule: &str, line: usize, msg: impl Into<String>) -> Violation {
        Violation { rule: rule.to_string(), line, msg: msg.into() }
    }
}

/// An item frozen into `types.rs` because a signature depends on it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Frozen {
    pub name: String,
    /// Normalized tokens (visibility and docs stripped) to detect redefinition.
    pub tokens: String,
}

/// Everything later stages need, saved as `vlab.json` in the workspace.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Analysis {
    pub entries: Vec<Entry>,
    pub frozen: Vec<Frozen>,
    pub types_rs: String,
    pub reference_rs: String,
    /// "verus" (default for new workspaces) or "kani".
    #[serde(default = "default_prover")]
    pub prover: String,
    /// Verus mode: the lifted reference's specs and which entries are proved.
    #[serde(default)]
    pub verus: Option<crate::verus::VerusInfo>,
}

fn default_prover() -> String {
    "kani".into()
}

pub const MAX_LINES: usize = 300;
pub const MAX_PUB_FNS: usize = 8;
pub const MAX_LEN: usize = 64;
pub const INT_NAMES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];
