import ErdosSwarm.Erdos398Small

/-!
# Brocard pairs for `n ≤ 2000`

`ErdosSwarm.Erdos398Small.sq_iff_of_le` classifies the possible factorials.
Injectivity of squaring on ℕ determines the corresponding roots.
-/

namespace ErdosSwarm.Erdos398Pairs

open Nat

/-- The natural solutions of `n! + 1 = m²` with `n ≤ 2000` are (4, 5), (5, 11), and (7, 71). -/
theorem factorial_add_one_eq_sq_iff {n m : ℕ} (hN : n ≤ 2000) :
    n ! + 1 = m ^ 2 ↔ (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) := by
  constructor
  · intro h
    have inj := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
    rcases (Erdos398Small.sq_iff_of_le n hN).1 ⟨m, h⟩ with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, inj h.symm⟩
    · exact Or.inr (Or.inl ⟨rfl, inj h.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, inj h.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end ErdosSwarm.Erdos398Pairs
