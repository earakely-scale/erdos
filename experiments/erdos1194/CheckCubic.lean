import ErdosSwarm

/-! Checks for the cubic greedy perfect difference set of Erdős problem 1194. -/

open Filter

namespace Erdos1194

/-- The FC statement, restated verbatim. -/
example : ∃ A : Set ℕ, IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ∀ a, IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 :=
  ErdosSwarm.Results.erdos_1194_variants_greedy_upper_bound

open ErdosSwarm.Erdos1194

/-- Unpacked in `ℕ`: `a_n ≤ 40 n³` for the explicit set. -/
example : IsPerfectDifferenceSetInt cubicSet ∧
    ∀ n a, 0 < n → IsLargerElement cubicSet n a → a ≤ 40 * n ^ 3 :=
  ⟨cubicSet_isPerfectDifferenceSetInt, fun _ _ hn ha ↦ larger_le hn ha⟩

/-- The candidate set has at most `2m³ + 3m² + 3m` elements. -/
example (A : Finset ℕ) (d : ℕ) :
    (bad A d).card ≤ 2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card :=
  card_bad_le A d

theorem pick_eq {A : Finset ℕ} {d z : ℕ} (hz : 0 < z) (hzb : z ∉ bad A d)
    (hlt : ∀ y < z, 0 < y → y ∈ bad A d) : pick A d = z := by
  unfold pick
  rw [Nat.find_eq_iff]
  exact ⟨⟨hz, hzb⟩, fun y hy ⟨h0, hb⟩ ↦ hb (hlt y hy h0)⟩

/-- `bad {1, 2} 2 = {0, 1, 2, 3, 4}`, so step 2 adds `5` and `7`. -/
example : bad {1, 2} 2 = {0, 1, 2, 3, 4} := by decide

theorem cseq_one : cseq 1 = {1, 2} := by
  have : pick ∅ 1 = 1 := pick_eq (by decide) (by decide) (by decide)
  simp only [cseq, cstep, this]
  decide

theorem cseq_two : cseq 2 = {1, 2, 5, 7} := by
  have : pick {1, 2} 2 = 5 := pick_eq (by decide) (by decide) (by decide)
  rw [show cseq 2 = cstep (cseq 1) 2 from rfl, cseq_one]
  simp only [cstep, this]
  decide

/-- `a_1 = 2`, `a_2 = 7`, `a_3 = 5` in the notation of the problem. -/
example : IsLargerElement cubicSet 1 2 ∧ IsLargerElement cubicSet 2 7 ∧
    IsLargerElement cubicSet 3 5 := by
  have h : ∀ x ∈ ({1, 2, 5, 7} : Finset ℕ), x ∈ cubicSet := fun x hx ↦
    mem_cubicSet (n := 2) (by rw [cseq_two]; exact hx)
  exact ⟨⟨h 2 (by decide), 1, h 1 (by decide), rfl⟩, ⟨h 7 (by decide), 5, h 5 (by decide), rfl⟩,
    ⟨h 5 (by decide), 2, h 2 (by decide), rfl⟩⟩

/-- `a_2 = 7` is the only larger element for `n = 2`, by FC's `IsLargerElement.unique`. -/
example (a : ℕ) (ha : IsLargerElement cubicSet 2 a) : a = 7 := by
  refine IsLargerElement.unique cubicSet_isPerfectDifferenceSetInt (by norm_num) ha ?_
  exact ⟨mem_cubicSet (n := 2) (by rw [cseq_two]; decide), 5,
    mem_cubicSet (n := 2) (by rw [cseq_two]; decide), rfl⟩

end Erdos1194

/--
info: 'ErdosSwarm.Results.erdos_1194_variants_greedy_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1194_variants_greedy_upper_bound
