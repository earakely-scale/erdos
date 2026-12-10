import ErdosSwarm

/-! The prime divisor 2 of `Nat.choose 4 2` attains equality in the non-strict bound. -/

namespace Erdos384

example :
    ¬ ∀ n k : ℕ, 1 < k → k < n - 1 → (n, k) ≠ (7, 3) → (n, k) ≠ (7, 4) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p < n :=
  ErdosSwarm.Results.erdos_384_variants_strict

example : Nat.choose 4 2 = 6 := by decide

example : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.choose 4 2 ∧ 2 * p ≤ 4 :=
  ⟨2, by decide, by decide, by decide⟩

end Erdos384

/--
info: 'ErdosSwarm.Results.erdos_384_variants_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_384_variants_strict
