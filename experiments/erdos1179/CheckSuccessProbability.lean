import ErdosSwarm

/-! Checks for the zero success probability below `log₂ |G|` in Erdős problem 1179. -/

open Finset

namespace Erdos1179

variable {G : Type*} [AddCommGroup G] [Fintype G]

-- The general theorem, restated.
example {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) {k : ℕ} (hk : 2 ^ k < Fintype.card G) :
    successProbability G ε k = 0 :=
  ErdosSwarm.Erdos1179.successProbability_eq_zero hε₀ hε hk

-- Positive success probability forces `|G| ≤ 2 ^ k`, derived from the zero-probability result.
example {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) {k : ℕ} (hpos : 0 < successProbability G ε k) :
    Fintype.card G ≤ 2 ^ k := by
  by_contra h
  have hzero := ErdosSwarm.Erdos1179.successProbability_eq_zero (G := G) hε₀ hε
    (Nat.lt_of_not_le h)
  linarith

-- The module's packaged form of the same consequence.
example {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) {k : ℕ} (hpos : 0 < successProbability G ε k) :
    Fintype.card G ≤ 2 ^ k :=
  ErdosSwarm.Erdos1179.card_le_of_successProbability_pos hε₀ hε hpos

-- `2 ^ 2 = 4 < 5`, so no 2-subset of `ZMod 5` is `1/2`-balanced.
example : successProbability (ZMod 5) (1 / 2) 2 = 0 :=
  ErdosSwarm.Erdos1179.successProbability_eq_zero (by norm_num) (by norm_num)
    (by simp [ZMod.card])

end Erdos1179

/--
info: 'ErdosSwarm.Erdos1179.successProbability_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1179.successProbability_eq_zero

/--
info: 'ErdosSwarm.Erdos1179.card_le_of_successProbability_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1179.card_le_of_successProbability_pos
