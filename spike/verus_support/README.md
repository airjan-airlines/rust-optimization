# What this Verus/vstd version supports (tested 2026-12-16)

Verus 0.2026.12.06.d8ac11a, vstd 0.0.0-2026-12-06-0432. Run `./run.sh` to re-check after an upgrade.

| Construct | Result |
|---|---|
| `zip`, `enumerate`, `map`+closure+`collect`, `fold`+closure, `filter`, `rev`, `skip`, `take`, `chunks`, `iter_mut` | supported (`zip_vs_index.rs`: a zip loop and an index loop proved against the same spec) |
| `.sum()` | supported; needs a no-overflow fact (`sum_method.rs` fails without one, as expected) |
| closures with specs, generics over traits with specced methods, `dyn Trait` calls to specced methods | supported |
| `&str`/`String` basics, HashMap get/insert, Option and `?`, slice `copy_from_slice`/`swap`/`reverse`/`sort_unstable` | supported |
| `wrapping_*`, `checked_*`, `saturating_*`, `rotate_*`, `count_ones`, `leading_zeros`, u128, exec recursion, MaybeUninit | supported |
| atomics `load` | compiles, but the spec says nothing about the value loaded |
| float `+ - * /` | compiles, but two identical computations are **not** provably equal (`float_eq*.rs` fail by design: vstd leaves NaN bits unspecified) |
| `cfg` inside `verus!` | compiles; banned by our pipeline anyway (the proof would cover only this machine's config) |
| `windows`, `chunks_exact`, `step_by`, integer `pow`, `rem_euclid`, `/` by `NonZero`, `println!` | **not supported** |

Expected "proof failed" lines: `float_eq`, `float_eq_inline`, `sum_method`, `nonzero_div` (the point of those tests), plus `iter_mut` and `u128`, whose tests only check that Verus accepts the construct (their proofs are deliberately minimal). `numops.rs` is the version without `pow`; `pow_only.rs` shows `pow` is rejected.
