import ErdosSwarm

/-!
# Check: Erdős #682, `erdos_682.variants.dickson_counterexample`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos682/dickson/CheckDickson.lean`
-/

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos682.erdos_682.variants.dickson_counterexample :=
  ErdosSwarm.Results.erdos_682_variants_dickson_counterexample

-- The same statement, written out token for token as in FC (lines 77-79 of 682.lean), with
-- `open Erdos682` so that `p` is FC's `Erdos682.p`.
open Erdos682 in
example (d : ℕ) (h₁ : (2183 + 30030 * d).Prime)
    (h₂ : (2201 + 30030 * d).Prime) : ∃ n, p n = 2183 + 30030 * d ∧ p (n + 1) = 2201 + 30030 * d ∧
      ∀ m ∈ Set.Ioo (p n) (p (n + 1)), m.minFac < p (n + 1) - p n :=
  ErdosSwarm.Erdos682.dickson_counterexample d h₁ h₂

-- Each of `2184, …, 2200` has a prime factor at most `13`.
example : ∀ i ∈ Finset.Icc 1 17, ∃ q, q.Prime ∧ q ≤ 13 ∧ q ∣ 2183 + i ∧ q ∣ 30030 :=
  fun i hi => ErdosSwarm.Erdos682.exists_small_prime_dvd i (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2

-- Instance `d = 24` (the least `d` with both numbers prime): `722903` and `722921` are
-- consecutive primes, and every number between them has least prime factor below `18`.
example : ∃ n, _root_.Erdos682.p n = 722903 ∧ _root_.Erdos682.p (n + 1) = 722921 ∧
    ∀ m ∈ Set.Ioo (_root_.Erdos682.p n) (_root_.Erdos682.p (n + 1)),
      m.minFac < _root_.Erdos682.p (n + 1) - _root_.Erdos682.p n :=
  ErdosSwarm.Erdos682.dickson_counterexample 24 (by norm_num) (by norm_num)

#print axioms ErdosSwarm.Results.erdos_682_variants_dickson_counterexample
#print axioms ErdosSwarm.Erdos682.dickson_counterexample
