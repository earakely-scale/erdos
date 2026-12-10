import ErdosSwarm

/-! Checks for the residue colouring in Erdős problem 1187, part (ii). -/

namespace Erdos1187

example : ¬ ∀ k : ℕ, 3 ≤ k →
    ∀ (κ : Type) [Finite κ] (c : ℤ → κ), ∃ (a : ℤ) (p : ℕ) (S : Set ℤ), p.Prime ∧
      S.IsAPOfLengthWith k a p ∧ ∃ γ : κ, ∀ n ∈ S, c n = γ :=
  ErdosSwarm.Results.erdos_1187_parts_ii

example : ((5 + 2 : ℤ) : ZMod 4) ≠ ((5 : ℤ) : ZMod 4) :=
  ErdosSwarm.Erdos1187.prime_step_ne 5 2 Nat.prime_two

example : ((5 : ℤ) : ZMod 4) ≠ ((5 + 2 : ℤ) : ZMod 4) := by decide

end Erdos1187

/--
info: 'ErdosSwarm.Results.erdos_1187_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1187_parts_ii
