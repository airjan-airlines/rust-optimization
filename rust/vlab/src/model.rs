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
        }
    }
    pub fn is_wide(&self) -> bool {
        match self {
            Ty::Int { name } => name.contains("128"),
            Ty::Array { elem, .. } => elem.is_wide(),
            Ty::Tuple { elems } => elems.iter().any(|e| e.is_wide()),
            Ty::Bool => false,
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
}

impl ParamKind {
    pub fn is_mut(&self) -> bool {
        matches!(self, ParamKind::MutSlice { .. } | ParamKind::MutArray { .. })
    }
    pub fn is_slice(&self) -> bool {
        matches!(self, ParamKind::Slice { .. } | ParamKind::MutSlice { .. })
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
}

pub const MAX_LINES: usize = 300;
pub const MAX_PUB_FNS: usize = 8;
pub const MAX_LEN: usize = 64;
pub const INT_NAMES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];
