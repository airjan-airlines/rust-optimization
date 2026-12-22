"""vopt extract / extract-check on a small generic, nested function (needs the vlab binary)."""
from pathlib import Path

from vopt.crate.extract import check_back, extract_crate

SRC = """
pub struct Op;
impl Op {
    pub fn run(&self, v: &[f32]) -> f32 {
        fn norm<T: num_traits::Float + num_traits::AsPrimitive<f32>>(v: &[T]) -> f32 {
            let s = v.iter().map(|&x| { let x = x.as_(); x * x }).sum::<f32>();
            s.sqrt() + helper(T::zero().as_())
        }
        fn helper(x: f32) -> f32 { x * 2.0 }
        norm(v)
    }
}
"""


def test_extract_and_check_back(tmp_path: Path):
    src = tmp_path / "ops.rs"
    src.write_text(SRC)
    out = tmp_path / "x"
    r = extract_crate(src, "norm", {"T": "f32"}, out)
    assert r["ok"], r
    lib = (out / "src" / "lib.rs").read_text()
    assert "pub fn norm(v: &[f32]) -> f32" in lib and "pub fn helper" in lib and "0.0f32" in lib
    assert check_back(out, src)["ok"]
    patched = tmp_path / "patched.rs"
    patched.write_text(SRC.replace("x * x }).sum::<f32>()", "x * x }).fold(0.0, |a, b| b + a)"))
    assert not check_back(out, patched)["ok"]
    # the proved file carries the same change -> OK
    (out / "src" / "lib.rs").write_text(lib.replace(".sum::<f32>()", ".fold(0.0, |a, b| b + a)"))
    assert check_back(out, patched)["ok"]
