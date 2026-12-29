"""Generate ieee32.rs (IEEE 754 binary32 / f32) from ieee64.rs (binary64 / f64).

ieee64.rs is the single source of truth: every definition, trusted rule and proof is written
once. This script swaps the format constants (mantissa 52 -> 23 bits, exponent 11 -> 8 bits,
bias 1023 -> 127, ...) and renames every item with a `32` suffix (fval -> fval32, fadd ->
fadd32, ...) so a crate can use both models at once. It then appends the f32 <-> f64 casts.

Usage: python3 gen_ieee32.py          (writes ieee32.rs next to this file)
       python3 gen_ieee32.py --check  (fails if ieee32.rs is out of date)
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).parent

# exact tokens (with suffix) -> binary32 equivalent
LITERALS = {
    # bit patterns
    "0x8000_0000_0000_0000u64": "0x8000_0000u32",  # sign bit
    "0xF_FFFF_FFFF_FFFFu64": "0x7F_FFFFu32",  # mantissa mask
    "0x7ffu64": "0xffu32",  # exponent mask
    "52u64": "23u32",  # mantissa width (shift)
    "0u64": "0u32",
    "0x7ff0_0000_0000_0000u64": "0x7F80_0000u32",  # +inf
    "0xfff0_0000_0000_0000u64": "0xFF80_0000u32",  # -inf
    "0x7ff8_0000_0000_0000u64": "0x7FC0_0000u32",  # standard NaN
    "0x7fef_ffff_ffff_ffffu64": "0x7F7F_FFFFu32",  # MAX
    "0xffef_ffff_ffff_ffffu64": "0xFF7F_FFFFu32",  # MIN
    "0x0010_0000_0000_0000u64": "0x0080_0000u32",  # MIN_POSITIVE (smallest normal)
    "0x3cb0_0000_0000_0000u64": "0x3400_0000u32",  # EPSILON (2^-52 -> 2^-23)
    "0x4005_bf0a_8b14_5769u64": "0x402D_F854u32",  # consts::E
    "0x3fd4_5f30_6dc9_c883u64": "0x3EA2_F983u32",  # consts::FRAC_1_PI
    "0x3fe6_a09e_667f_3bcdu64": "0x3F35_04F3u32",  # consts::FRAC_1_SQRT_2
    "0x3fe4_5f30_6dc9_c883u64": "0x3F22_F983u32",  # consts::FRAC_2_PI
    "0x3ff2_0dd7_5042_9b6du64": "0x3F90_6EBBu32",  # consts::FRAC_2_SQRT_PI
    "0x3ff9_21fb_5444_2d18u64": "0x3FC9_0FDBu32",  # consts::FRAC_PI_2
    "0x3ff0_c152_382d_7366u64": "0x3F86_0A92u32",  # consts::FRAC_PI_3
    "0x3fe9_21fb_5444_2d18u64": "0x3F49_0FDBu32",  # consts::FRAC_PI_4
    "0x3fe0_c152_382d_7366u64": "0x3F06_0A92u32",  # consts::FRAC_PI_6
    "0x3fd9_21fb_5444_2d18u64": "0x3EC9_0FDBu32",  # consts::FRAC_PI_8
    "0x4002_6bb1_bbb5_5516u64": "0x4013_5D8Eu32",  # consts::LN_10
    "0x3fe6_2e42_fefa_39efu64": "0x3F31_7218u32",  # consts::LN_2
    "0x3fd3_4413_509f_79ffu64": "0x3E9A_209Bu32",  # consts::LOG10_2
    "0x3fdb_cb7b_1526_e50eu64": "0x3EDE_5BD9u32",  # consts::LOG10_E
    "0x400a_934f_0979_a371u64": "0x4054_9A78u32",  # consts::LOG2_10
    "0x3ff7_1547_652b_82feu64": "0x3FB8_AA3Bu32",  # consts::LOG2_E
    "0x4009_21fb_5444_2d18u64": "0x4049_0FDBu32",  # consts::PI
    "0x3ff6_a09e_667f_3bcdu64": "0x3FB5_04F3u32",  # consts::SQRT_2
    "0x4019_21fb_5444_2d18u64": "0x40C9_0FDBu32",  # consts::TAU
    "0x4000_0000_0000_0000u64": "0x4000_0000u32",  # 2.0
    "0x3FE0_0000_0000_0000u64": "0x3F00_0000u32",  # 0.5
    "0x3FF0_0000_0000_0000u64": "0x3F80_0000u32",  # 1.0
    "1022u64": "126u32", "1023u64": "127u32", "1024u64": "128u32",  # biased exponents of 0.5, 1.0, 2.0
    # powers of two as hex
    "0x20_0000_0000_0000nat": "0x100_0000nat", "0x20_0000_0000_0000": "0x100_0000",  # 2^53 -> 2^24
    "0x10_0000_0000_0000nat": "0x80_0000nat", "0x10_0000_0000_0000": "0x80_0000",  # 2^52 -> 2^23
    "0x8_0000_0000_0000nat": "0x40_0000nat", "0x8_0000_0000_0000": "0x40_0000",  # 2^51 -> 2^22
    # decimal
    "9007199254740992": "16777216",  # 2^53 -> 2^24 (1/u)
    "9007199254740991": "16777215",  # 2^53 - 1 -> 2^24 - 1 (largest significand)
    "1075": "150", "1074": "149",  # subnormal exponents (2^-1074 -> 2^-149 is the smallest subnormal)
    "1024": "128", "1023": "127", "1022": "126",  # exponent range (overflow 2^1024 -> 2^128; smallest normal 2^-1022 -> 2^-126)
    "971": "104", "970": "103", "907": "40",  # MAXF = (2^53-1) 2^971 -> (2^24-1) 2^104; 971-64 -> 104-64
    "53": "24", "52": "23", "51": "22",  # precision, mantissa bits
}
KEEP = {"0x1_0000_0000_0000_0000", "0x1_0000_0000_0000_0000nat", "64"}  # 2^64 (int casts): unchanged

NUM = re.compile(r"\b(0x[0-9A-Fa-f_]+|[0-9][0-9_]*)(u64|u32|nat|int)?\b")


# substrings where a number is NOT a format constant (kept verbatim)
PROTECT = ["(1 as real) / (1024 as real)"]  # U <= 1/1024: a convenient small bound, true for both formats


def swap_numbers(code: str) -> str:
    keep = {}
    for k, p in enumerate(PROTECT):
        tag = f"@@PROTECT{chr(65 + k)}@@"
        keep[tag] = p
        code = code.replace(p, tag)

    def rep(m: re.Match) -> str:
        tok = m.group(0)
        if tok in KEEP:
            return tok
        return LITERALS.get(tok, tok)

    code = NUM.sub(rep, code)
    for tag, p in keep.items():
        code = code.replace(tag, p)
    return code


# the same constants as they appear in comments (2^k notation)
COMMENT_POW = {"2^-1075": "2^-150", "2^-1074": "2^-149", "2^-1022": "2^-126", "2^-1021": "2^-125", "2^-53": "2^-24",
               "2^1024": "2^128", "2^971": "2^104", "2^970": "2^103", "2^53": "2^24"}
COMMENT_POW_RE = re.compile("|".join(re.escape(k) for k in sorted(COMMENT_POW, key=len, reverse=True)) + r"(?!\d)")


def split_comments(src: str):
    """Yield (is_code, text) chunks so numbers inside comments (e.g. 'IEEE 754-2019') stay."""
    for line in src.splitlines(keepends=True):
        i = line.find("//")
        if i < 0:
            yield True, line
        else:
            yield True, line[:i]
            yield False, line[i:]


def suffix(name: str) -> str:
    return name + ("_32" if name[-1].isdigit() else "32")


CASTS = '''
// ============================================================================ 6. f32 <-> f64 casts (trusted)

/// `x as f64` for an f32: exact (every f32 is an f64)
pub open spec fn res_widen32(x: f32, o: f64) -> bool {
    if isnan32(x) { f64m::isnan(o) }
    else if isinf32(x) { f64m::isinf(o) && f64m::neg(o) == neg32(x) }
    else { f64m::fin(o) && f64m::fval(o) == fval32(x) && f64m::neg(o) == neg32(x) }
}

/// `x as f32` for an f64: correctly rounded to f32 (zero keeps its sign; overflow gives infinity)
pub open spec fn res_narrow32(x: f64, o: f32) -> bool {
    if f64m::isnan(x) { isnan32(o) }
    else if f64m::isinf(x) { inf_res32(o, f64m::neg(x)) }
    else { rounded32(f64m::fval(x), f64m::neg(x), o) }
}

#[verifier::external_body]
pub broadcast proof fn ax_widen32(x: f32, o: f64) requires #[trigger] float_cast_spec::<f32, f64>(x, o) ensures res_widen32(x, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_narrow32(x: f64, o: f32) requires #[trigger] float_cast_spec::<f64, f32>(x, o) ensures res_narrow32(x, o) {}

pub broadcast group group_ieee32_casts { ax_widen32, ax_narrow32 }

} // verus!
'''


def generate() -> str:
    src = (HERE / "ieee64.rs").read_text()
    # every item this file defines gets a 32 suffix
    names = set(re.findall(r"\bfn\s+([A-Za-z_]\w*)", src)) | set(re.findall(r"\bconst\s+([A-Za-z_]\w*)", src))
    names |= set(re.findall(r"\bbroadcast group\s+([A-Za-z_]\w*)", src))
    names -= {"group_ieee64"}  # becomes group_ieee32 below
    names -= {"vopt_deref_f64"}  # becomes vopt_deref_f32 (the name the erasure knows)
    ident = re.compile(r"\b(" + "|".join(sorted(names, key=len, reverse=True)) + r")\b")
    out = []
    for is_code, chunk in split_comments(src):
        if is_code:
            chunk = swap_numbers(chunk)
            chunk = chunk.replace("SIGN: u64", "SIGN: u32").replace("b: u64", "b: u32").replace("u32) as u64", "u32) as u32")
            chunk = ident.sub(lambda m: suffix(m.group(1)), chunk)
        if not is_code:
            chunk = COMMENT_POW_RE.sub(lambda m: COMMENT_POW[m.group(0)], chunk)
        chunk = chunk.replace("f64", "f32").replace("ieee64", "ieee32").replace("binary64", "binary32")
        out.append(chunk)
    s = "".join(out)
    head = (
        "//! GENERATED by gen_ieee32.py from ieee64.rs -- do not edit by hand.\n"
        "//! Same model for f32: every item carries a `32` suffix (fval32, fadd32, same32, ...).\n"
    )
    s = head + s
    s = s.replace("use vstd::prelude::*;", "use vstd::prelude::*;\n#[allow(unused_imports)]\nuse crate::vopt_ieee64 as f64m;", 1)
    i = s.rindex("} // verus!")
    return s[:i] + CASTS.lstrip("\n")


if __name__ == "__main__":
    text = generate()
    dst = HERE / "ieee32.rs"
    if "--check" in sys.argv:
        ok = dst.exists() and dst.read_text() == text
        print("ieee32.rs is up to date" if ok else "ieee32.rs is OUT OF DATE: run gen_ieee32.py")
        sys.exit(0 if ok else 1)
    dst.write_text(text)
    print(f"wrote {dst} ({len(text.splitlines())} lines)")
