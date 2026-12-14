# Erdős #694, Carmichael's question, for 0 < n ≤ 100

FC `erdos_694.variants.carmichael` (research open) asks whether some `n > 0` has exactly one
`m` with `φ m = n`. Carmichael conjectured that none does. `ErdosSwarm/Erdos694Small.lean`
proves `carmichael_le_100 : ¬ ∃ n > 0, n ≤ 100 ∧ ∃! m, Nat.totient m = n`: no witness lies in
(0, 100].

**Lean-checked** (axioms propext, Classical.choice, Quot.sound; no sorry, admit or native_decide):
- `primeFactor_le`: a prime factor `p` of `m` has `p - 1 = φ p ∣ φ m`, so `p ≤ φ m + 1`.
- `mul_prod_le`, `le_bound`: with Mathlib's `Nat.totient_mul_prod_primeFactors`, every `m` with
  `0 < φ m ≤ X` has `m ≤ bound X = X · ∏ p / ∏ (p − 1)` (products over primes `p ≤ X + 1`).
  This holds for every `X`; `bound_100 : bound 100 = 839`.
- `not_unique`: for every `X` and any list `C` passing `certOK X (bound X) C`, no `0 < n ≤ X` has
  a unique preimage. `certOK` asks that every `m ≤ bound X` with `0 < φ m ≤ X` has
  `C.getD m 0 ≠ m` with the same `φ`.
- `cert_ok : certOK 100 839 cert`, by `decide +kernel`. φ is computed by `phiC n`, a gcd count
  over `List.range n`, and `phiC_eq` proves it equals `Nat.totient n`.

**Not covered:** n > 100. The bound is crude (the largest actual preimage of a value ≤ 100 is
420, against 839), and the gcd-count φ makes the kernel check grow like `bound X ²`.
The literature (Ford, 1998) verifies Carmichael's conjecture far beyond this range. That is
cited only. Nothing here checks it.

**Stdlib check:** `python3 -I experiments/erdos694/small/check.py ErdosSwarm/Erdos694Small.lean`
reads X, B and `cert` from the Lean file. With separate code (φ from the factorisation, and a sieve),
it recomputes `bound 100 = 839`, re-checks every `certOK` condition, and counts the preimages
≤ 839 of each 1 ≤ n ≤ 100 directly. No n has exactly one. It prints ALL PASS.

The fixture `CheckSmall.lean` restates the FC body token for token (rfl against `type_of%`),
applies the theorem, evaluates two certificate entries and pins the axioms.
