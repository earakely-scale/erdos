import ErdosSwarm

/-! # The greedy Sidon prefix, term bound, and asymptotic counting bound -/

open Filter Finset ErdosSwarm.Erdos39

example (N : ℕ) : greedySidonStage N = Finset.greedySidonBelow N :=
  greedySidonStage_eq_greedySidonBelow N

example (N : ℕ) :
    (Finset.greedySidonBelow N : Set ℕ) = Set.range Finset.greedySidon ∩ Set.Icc 1 N :=
  coe_greedySidonBelow N

example (k : ℕ) : Finset.greedySidon k ≤ k + 1 + (k + 1).choose 3 :=
  greedySidon_le_add_choose k

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (6 - ε) * (N : ℝ) ≤ ((Finset.greedySidonBelow N).card : ℝ) ^ 3 :=
  eventually_mul_le_cube_card_greedySidonBelow ε hε

example : greedySidonBelow 0 = ∅ := by rw [← greedySidonStage_eq_greedySidonBelow]; rfl

example : greedySidonBelow 3 = {1, 2} := by
  rw [← greedySidonStage_eq_greedySidonBelow]
  decide +kernel

example : greedySidon 0 = 1 ∧ greedySidon 0 ≤ 1 := ⟨rfl, greedySidon_le_add_choose 0⟩

-- The fourth term attains the upper bound. Exactly three terms occur through seven.
example : greedySidon 3 = 8 := by
  have hcount : (greedySidonBelow 7).card = 3 := by
    rw [← greedySidonStage_eq_greedySidonBelow]
    decide +kernel
  have hlt := ErdosSwarm.Erdos340.lt_greedySidon_ncard 7
  rw [← coe_greedySidonBelow, Set.ncard_coe_finset, hcount] at hlt
  have hupper : greedySidon 3 ≤ 8 := greedySidon_le_add_choose 3
  omega

#print axioms ErdosSwarm.Erdos39.greedySidonStage_eq_greedySidonBelow
#print axioms ErdosSwarm.Erdos39.coe_greedySidonBelow
#print axioms ErdosSwarm.Erdos39.greedySidon_le_add_choose
#print axioms ErdosSwarm.Erdos39.eventually_mul_le_cube_card_greedySidonBelow
