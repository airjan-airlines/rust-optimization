# Verus guide (for this pipeline)

Verus verifies Rust code annotated with specifications. You write ordinary Rust ("exec" code) plus
annotations; Verus turns them into logic and asks the Z3 SMT solver to prove them. Ghost code
(spec/proof functions, requires/ensures, invariants, `proof { }` blocks, `assert`) is erased when
the code is compiled normally, so it costs nothing at run time.

## How equivalence is established here

1. The **lifted reference** (`vref`) is the original code, unchanged, plus specs and proofs. Each
   proved entry point has an `ensures` clause that pins every output to one value, e.g.
   `ensures r == spec_encoded_len(v)`. Verus has proved the original meets it.
2. Your candidate must keep **exactly** the same signature (including the return-value name, e.g.
   `-> (r: usize)`) and the same `requires`/`ensures`, token for token.
3. If Verus proves your candidate, it returns exactly what the original returns, for every input.
   No bounds, no sampling: all inputs.
4. Your code is also run against the original on ~10,000 random inputs and benchmarked first, so a
   wrong idea fails fast with a concrete failing input.

Everything the reference defines (`spec fn`s, lemmas) is in scope in your module through
`use crate::vref::*;` and the frozen types through `use crate::types::*;` (both added for you).
**Use them; never redefine them** (defining an item with the same name is rejected). Name your own
helpers and lemmas differently (e.g. prefix `fast_` or `cand_`).

## File shape

```rust
use vstd::prelude::*;

verus! {

// your private spec fns, lemmas, helpers ...

pub fn encoded_len(v: u64) -> (r: usize)
    ensures r == spec_encoded_len(v)      // copied verbatim from the reference
{
    ...
}

} // verus!

// Functions the reference left OUTSIDE verus! are "tested only": you may also leave your version
// outside verus! (plain Rust). Proved entry points MUST be inside verus!.
```

## Modes

- `spec fn` — mathematical definitions. No side effects, may use `int`, `nat`, `Seq`, quantifiers,
  recursion (with `decreases`). `open spec fn` exposes the body to other modules; `closed` hides it.
- `proof fn` — lemmas. `requires` = hypotheses, `ensures` = conclusion. Body is the proof.
  Recursive lemmas give you induction: `decreases n` and call yourself on a smaller argument.
- `fn` (exec) — normal code. Verus checks: no arithmetic overflow/underflow, indexing in bounds,
  division by zero, every `requires` of callees, termination (`decreases` on loops/recursion).

## Types in specs

- `int` and `nat` are unbounded mathematical integers. Exec integers convert with `x as int`.
- Exec arithmetic must not overflow: either prove bounds (invariants) or use
  `wrapping_add/sub/mul`, `checked_*`, `overflowing_*` (vstd has specs for these).
- In spec code, `+ - *` on `u64` values are computed in `int` (no overflow); cast back with
  `as u64` (which truncates: `(x + y) as u64`).
- `x@` is the "view": `[T; N]`, `&[T]`, `Vec<T>` view as `Seq<T>`. `a@.len()`, `a@[i]`.
- `Seq<T>`: `s.len()`, `s[i]`, `s.subrange(lo, hi)`, `s.take(n)`, `s.skip(n)`, `s.push(x)`,
  `s.drop_last()`, `s.last()`, `s1 + s2`, `Seq::empty()`, `seq![a, b]`, `Seq::new(n, |i: int| f(i))`,
  `s.update(i, v)`. Extensional equality: `s1 =~= s2` (prove equal element-wise, then `==` holds).
- In ensures for a `&mut` parameter `p`, `old(p)` is the value before the call and `p` (or `*p`)
  after, e.g. `ensures p@.len() == old(p)@.len(), forall|i: int| 0 <= i < n ==> p@[i] == ...`.

## Loops

```rust
let mut i: usize = 0;
let mut acc: u64 = 0;
while i < n
    invariant
        0 <= i <= n,
        n <= a.len(),
        acc == spec_sum(a@.take(i as int)),   // relate the state to the spec on the prefix
    decreases n - i
{
    proof { lemma_take_succ(a@, i as int); }  // help Z3 with the step if needed
    acc = acc.wrapping_add(a[i]);
    i += 1;
}
```

- Every `while`/`loop` needs `decreases` (an expression that strictly decreases and stays >= 0).
- Invariants must hold before the loop, be preserved by the body, and (with the negated condition)
  imply what you need after the loop. **Variables not mentioned in the invariant are forgotten**
  inside the loop body — restate bounds like `n <= a.len()` and facts about unchanged arrays.
- `loop { ... }` with `break`: use `invariant` plus `ensures` on the loop for the state at `break`
  (`loop invariant P, ensures Q, decreases d { ... }`).
- `for i in 0..n invariant ... { }` works for integer ranges; in the invariant, `i` is the next value.
- Iterator loops and adapters ARE supported (vstd specs them): `for x in it: a.iter()`,
  `.iter_mut()`, `.zip()`, `.enumerate()`, `.map(closure)`, `.filter(closure)`, `.rev()`,
  `.skip()`, `.take()`, `.chunks()`, `.fold()`, `.sum()`, `.collect()`. Name the iterator before
  `:` and use its position in the invariant:
  ```rust
  for (x, y) in it: a.iter().zip(b.iter())
      invariant a.len() == b.len(), s == dot(a@, b@, it.index@ as int),
  { s = s + (*x as u64) * (*y as u64); }
  ```
  Closures can carry specs: `|x: u8| -> (y: u16) ensures y == 2 * x { (x as u16) * 2 }`.
  NOT supported: `.windows()`, `.chunks_exact()`, `.step_by()` (rewrite those as index loops).

## Helping the solver

- `assert(P);` — a stepping stone. Often enough to unlock a proof.
- `assert(P) by (bit_vector);` — decides bit-level facts on fixed-width integers (`&`, `|`, `^`,
  `<<`, `>>`, `!`, `+ - *` with wraparound, comparisons). The formula may mention **only** fixed-width
  integer variables and literals: no `int`, no spec fn calls, no `as int`. Pass facts it needs with
  `assert(P) by (bit_vector) requires Q;` (Q is also bit-vector only). Suffix literals with the
  type when shifts mix types: `x >> 7u64`.
- `assert(P) by (nonlinear_arith) requires Q;` — for multiplication/division between variables
  (Z3 does not reason well about nonlinear arithmetic by default). Only the `requires` facts are
  available inside.
- `assert(P) by (compute);` / `by (compute_only)` — evaluate a closed computation (e.g. a small
  table or a spec fn on constants).
- `reveal_with_fuel(f, n);` — unfold a recursive spec fn `f` n levels (default fuel is 1).
- `reveal(f);` — for `#[verifier::opaque]` spec fns.
- Lemma calls: `proof { lemma_foo(x); }` in exec code, or just `lemma_foo(x);` in proof code.
- `assert forall|i: int| 0 <= i < n implies P(i) by { ... }` — prove a quantified fact.
- `broadcast use vstd::arithmetic::div_mod::group_div_basics;` (at module level or in a proof
  block) turns a group of lemmas on automatically. Useful groups: `vstd::seq_lib::group_seq_properties`,
  `vstd::arithmetic::mul::group_mul_properties`, `vstd::arithmetic::div_mod::group_mod_properties`,
  `vstd::arithmetic::power2::lemma_pow2_*` (call directly), `vstd::bits::*`.
- Quantifiers need triggers: `forall|i: int| 0 <= i < n ==> #[trigger] a[i] > 0`. If Verus says
  "could not infer triggers", mark the term that will appear in the facts you have.
- `ensures` of an exec helper is all callers know about it — give helpers precise ensures.
- Split hard proofs into small lemmas with explicit `requires`/`ensures`; prove them separately.
- `#[verifier::rlimit(60)]` on a function raises its solver budget (default here 30); prefer a
  better proof to a bigger budget.

## Integer and bit facts that come up constantly

- `x >> k == x / 2^k`, `x << k == x * 2^k` (when no overflow), `x & (2^k - 1) == x % 2^k`:
  prove for concrete widths with `by (bit_vector)`; vstd has `lemma_u64_shr_is_div`,
  `lemma_u64_shl_is_mul`, `lemma_u64_low_bits_mask_is_mod` (see the index).
- `leading_zeros`, `trailing_zeros`, `count_ones` have specs in `vstd::std_specs::bits`
  (`u64_leading_zeros(x)` etc.) with axioms you can call (`axiom_u64_leading_zeros(x)`).
- Casting: `(x as u8)` truncates; `x as u64` from `u8` zero-extends. Both are exact in
  `bit_vector` proofs.

## Typical error messages and what to do

- `postcondition not satisfied` — the ensures does not follow. Add asserts at the end that build up
  to it; check the invariant really implies it at loop exit.
- `invariant not satisfied before loop` / `at end of loop body` — the invariant is wrong or too
  weak; restate what the body preserves; add frame facts (unchanged arrays, bounds).
- `possible arithmetic underflow/overflow` — add the bound to an invariant/requires, or use
  wrapping ops where the original's semantics allow it.
- `precondition not satisfied` on `a[i]` — prove `i < a.len()` (put it in the invariant).
- `could not prove termination` — fix the `decreases` measure; for a spec fn recursing on
  `x >> 7`, use `decreases x via some_lemma` with a `#[via_fn] proof fn` proving `x >> 7 < x`.
- `assertion failed` inside `by (bit_vector)` — the formula is false for some bit pattern, or it
  needs a `requires`.
- `... is not supported` — that std function or type has no vstd spec (e.g. `windows`,
  `chunks_exact`, `step_by`, integer `pow`, `rem_euclid`, printing). Rewrite that construct with
  supported pieces. Check the vstd index for what has a spec.
- Timeouts / `rlimit exceeded` — the proof is too implicit: add intermediate asserts, split lemmas,
  avoid broad `broadcast use`, give triggers.

## Unsafe code and concurrency (when the original uses them)

- Raw pointers are supported through vstd's permission model: `vstd::raw_ptr` (`PointsTo<T>`
  permissions, `ptr_mut_read`, `ptr_mut_write`, `ptr_ref`), `vstd::simple_pptr::PPtr`. A pointer
  access needs the tracked permission for that address; Verus then proves validity and
  initialization.
- Atomics: `vstd::atomic` (`PAtomicU64`, ...) and `vstd::atomic_ghost` (atomics paired with a
  ghost invariant), `vstd::invariant` (`AtomicInvariant`, `LocalInvariant`), `vstd::rwlock`.
  Thread spawning: `vstd::thread::spawn`.
- If a function is too hard to verify, it can stay outside `verus!` as plain Rust ("tested only"),
  but then verified code cannot call it.

## Strategy that works

1. First make the code correct (tests show the exact failing input).
2. Write the invariant as "state so far == spec applied to the prefix processed so far".
3. Run the proof in your head for one iteration: what does Z3 need to see that the invariant
   still holds? Put that in an `assert`, or a lemma if it needs induction.
4. Bit tricks: state the trick as a standalone `assert(...) by (bit_vector)` over the concrete
   variables, then connect it to the spec with ordinary reasoning.
5. Keep the proof local: small helper lemmas with exact `requires`/`ensures` beat one giant body.
