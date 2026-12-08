import ErdosSwarm

/-! # Root-import checks for ordered collisions in greedy Sidon prefixes -/

open ErdosSwarm.Erdos39 Finset

example {N x : ℕ} (hx : x ∈ Icc 1 N) (hskip : x ∉ greedySidonStage N) :
    ∃ a ∈ greedySidonStage N, ∃ b ∈ greedySidonStage N, ∃ c ∈ greedySidonStage N,
      a < b ∧ b ≤ c ∧ c < x ∧ x + a = b + c :=
  exists_ordered_triple_of_greedy_skip hx hskip

example (N : ℕ) :
    N ≤ (greedySidonStage N).card + ((greedySidonStage N).card + 1).choose 3 :=
  greedySidonStage_card_choose_bound N

example (N : ℕ) :
    6 * N ≤ (greedySidonStage N).card ^ 3 + 5 * (greedySidonStage N).card :=
  six_mul_le_greedySidonStage_cube_add N

example : 0 = (greedySidonStage 0).card + ((greedySidonStage 0).card + 1).choose 3 := rfl

-- The first rejection comes from 3 + 1 = 2 + 2.
private lemma stage_three : greedySidonStage 3 = {2, 1} := by
  have h₁ : greedySidonStage 1 = {1} := by
    rw [greedySidonStage, greedySidonStage, if_pos (by decide)]
    simp
  have h₂ : greedySidonStage 2 = {2, 1} := by
    rw [greedySidonStage, h₁, if_pos (by decide)]
  rw [greedySidonStage, h₂, if_neg (by decide)]

example : 3 = (greedySidonStage 3).card + ((greedySidonStage 3).card + 1).choose 3 ∧
    6 * 3 = (greedySidonStage 3).card ^ 3 + 5 * (greedySidonStage 3).card := by
  rw [stage_three]
  decide

example : 3 ∉ greedySidonStage 3 ∧
    ∃ a ∈ greedySidonStage 3, ∃ b ∈ greedySidonStage 3, a < b ∧ b < 3 ∧ 3 + a = b + b := by
  rw [stage_three]
  exact ⟨by decide, 1, by decide, 2, by decide, by decide⟩

-- The rejection of 5 uses three distinct chosen elements.
example : ∃ a ∈ greedySidonStage 5, ∃ b ∈ greedySidonStage 5, ∃ c ∈ greedySidonStage 5,
    a < b ∧ b < c ∧ c < 5 ∧ 5 + a = b + c := by
  have h₄ : greedySidonStage 4 = {4, 2, 1} := by
    rw [greedySidonStage, stage_three, if_pos (by decide)]
  have h₅ : greedySidonStage 5 = {4, 2, 1} := by
    rw [greedySidonStage, h₄, if_neg (by decide)]
  rw [h₅]
  exact ⟨1, by decide, 2, by decide, 4, by decide, by decide⟩

#print axioms ErdosSwarm.Erdos39.exists_ordered_triple_of_greedy_skip
#print axioms ErdosSwarm.Erdos39.greedySidonStage_card_choose_bound
#print axioms ErdosSwarm.Erdos39.six_mul_le_greedySidonStage_cube_add
