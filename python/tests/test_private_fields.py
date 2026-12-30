from vopt.crate import bounds


def test_rewrite_private_fields(tmp_path):
    f = tmp_path / "h.rs"
    f.write_text("pub struct H {\n    population: u64,\n    pub open: u64,\n    /// doc\n    draws: Vec<u64>,\n}\n")
    spec = {"contracts": [{"fn": "H::cdf", "requires": ["self.draws.len() <= self.population", "self.open > 0"],
                           "ensures": ["r == self.population"]},
                          {"fn": "other", "requires": [], "ensures": ["self.population == 0"]}], "helpers": ""}
    got = bounds.rewrite_private_fields(spec, f)
    assert got == ["H::draws", "H::population"]
    c = spec["contracts"][0]
    assert c["requires"] == ["vopt_field_H_draws(*self).len() <= vopt_field_H_population(*self)", "self.open > 0"]
    assert c["ensures"] == ["r == vopt_field_H_population(*self)"]
    assert spec["contracts"][1]["ensures"] == ["self.population == 0"]  # not a method of H
    assert "pub closed spec fn vopt_field_H_draws(x: H) -> Vec<u64> { x.draws }" in spec["helpers"][-1]
