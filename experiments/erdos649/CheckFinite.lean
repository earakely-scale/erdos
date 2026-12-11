import ErdosSwarm

/-!
# Check: Erdős #649, `erdos_649.variants.finite` from Pólya's theorem (#368)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos649/CheckFinite.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos649.erdos_649.variants.finite :=
  ErdosSwarm.Results.erdos_649_variants_finite

-- The same statement, written out as in FC 649.lean.
section Literal

namespace Erdos649

example (p q : ℕ) : {n : ℕ | n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q}.Finite :=
  ErdosSwarm.Erdos649Finite.finite p q

end Erdos649

end Literal

-- The bridge to #368: `F n = max (P n) (P (n + 1))` for `n ≥ 1`.
example {n : ℕ} (hn : n ≠ 0) : Erdos368.F n = max n.maxPrimeFac (n + 1).maxPrimeFac :=
  ErdosSwarm.Erdos649Finite.F_eq_max hn

-- Instances: `8 = 2³` and `9 = 3²` lie in the set for `(p, q) = (2, 3)`; `F 8 = P 72 = 3`.
example : 8 ∈ {n : ℕ | n.maxPrimeFac = 2 ∧ (n + 1).maxPrimeFac = 3} := by
  refine ⟨?_, ?_⟩
  · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.maxPrimeFac_pow (by norm_num),
      Nat.prime_two.maxPrimeFac_eq_self]
  · rw [show (8 + 1 : ℕ) = 3 ^ 2 by norm_num, Nat.maxPrimeFac_pow (by norm_num),
      Nat.prime_three.maxPrimeFac_eq_self]

example : Erdos368.F 8 = 3 := by
  rw [ErdosSwarm.Erdos649Finite.F_eq_max (by norm_num),
    show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.maxPrimeFac_pow (by norm_num),
    Nat.prime_two.maxPrimeFac_eq_self,
    show (2 ^ 3 + 1 : ℕ) = 3 ^ 2 by norm_num, Nat.maxPrimeFac_pow (by norm_num),
    Nat.prime_three.maxPrimeFac_eq_self]
  rfl

/--
info: 'ErdosSwarm.Erdos649Finite.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos649Finite.finite

/--
info: 'ErdosSwarm.Erdos649Finite.F_eq_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos649Finite.F_eq_max

/--
info: 'ErdosSwarm.Results.erdos_649_variants_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_649_variants_finite
