import ErdosSwarm.Erdos955

/-!
# Density zero for unions of sparse finite blocks

If each element of the `k`th block is at least `2 ^ k` times the size of that
block, its contribution below `X` is at most `X / 2 ^ k`. The first finitely
many blocks have fixed total size, and the remaining bounds sum to a
geometric tail. The blocks may overlap.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open scoped Classical

/-- Below `X`, only indices below `X` can contribute to the union. -/
theorem filter_range_iUnion_sparse_blocks {F : ℕ → Finset ℕ}
    (hF : ∀ k, ∀ a ∈ F k, 2 ^ k * (F k).card ≤ a) (X : ℕ) :
    (range X).filter (· ∈ ⋃ k, (F k : Set ℕ)) =
      (range X).biUnion (fun k => (F k).filter (· < X)) := by
  ext a
  simp only [mem_filter, mem_range, Set.mem_iUnion, mem_coe, mem_biUnion]
  constructor
  · rintro ⟨haX, k, hak⟩
    refine ⟨k, ?_, hak, haX⟩
    calc
      k < 2 ^ k := k.lt_two_pow_self
      _ ≤ 2 ^ k * (F k).card := Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨a, hak⟩)
      _ ≤ a := hF k a hak
      _ < X := haX
  · rintro ⟨k, -, hak, haX⟩
    exact ⟨haX, k, hak⟩

private theorem card_filter_lt_le_geometric (B : Finset ℕ) (k X : ℕ)
    (hB : ∀ a ∈ B, 2 ^ k * B.card ≤ a) :
    ((B.filter (· < X)).card : ℝ) ≤ X * (1 / 2 : ℝ) ^ k := by
  by_cases h : (B.filter (· < X)).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨haB, haX⟩ := mem_filter.mp ha
    have hcount := (Nat.mul_le_mul_left (2 ^ k) (card_filter_le B (· < X))).trans
      ((hB a haB).trans haX.le)
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact_mod_cast hcount
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

private theorem partialDensity_iUnion_blocks_le {F : ℕ → Finset ℕ}
    (hF : ∀ k, ∀ a ∈ F k, 2 ^ k * (F k).card ≤ a) {J X : ℕ} (hJX : J ≤ X) (hX : 0 < X) :
    (⋃ k, (F k : Set ℕ)).partialDensity Set.univ X ≤
      (∑ k ∈ range J, ((F k).card : ℝ)) / X + 2 * (1 / 2 : ℝ) ^ J := by
  let B (k : ℕ) := (F k).filter (· < X)
  have hhead : ∑ k ∈ range J, ((B k).card : ℝ) ≤ ∑ k ∈ range J, ((F k).card : ℝ) :=
    sum_le_sum fun k _ => Nat.cast_le.mpr (card_filter_le (F k) (· < X))
  have hgeom : ∑ k ∈ Ico J X, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ J := calc
    _ ≤ (1 / 2 : ℝ) ^ J / (1 - 1 / 2) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring
  have htail : ∑ k ∈ Ico J X, ((B k).card : ℝ) ≤ X * (2 * (1 / 2 : ℝ) ^ J) := calc
    _ ≤ ∑ k ∈ Ico J X, (X : ℝ) * (1 / 2 : ℝ) ^ k :=
      sum_le_sum fun k _ => card_filter_lt_le_geometric (F k) k X (hF k)
    _ = (X : ℝ) * ∑ k ∈ Ico J X, (1 / 2 : ℝ) ^ k := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg X)
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [partialDensity_eq_filter, filter_range_iUnion_sparse_blocks hF, div_le_iff₀ hX',
    add_mul, div_mul_cancel₀ _ hX'.ne', mul_comm (2 * _)]
  calc
    _ ≤ ∑ k ∈ range X, ((B k).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := range X) (t := B))
    _ = _ := (sum_range_add_sum_Ico _ hJX).symm
    _ ≤ _ := add_le_add hhead htail

/-- A countable union of finite blocks has natural density zero if every element of
the `k`th block is at least `2 ^ k` times its cardinality. -/
theorem hasDensity_zero_iUnion_sparse_blocks {F : ℕ → Finset ℕ}
    (hF : ∀ k, ∀ a ∈ F k, 2 ^ k * (F k).card ≤ a) :
    (⋃ k, (F k : Set ℕ)).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall (fun X => ha.trans_le (by positivity)), ?_⟩
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hhead := (tendsto_const_div_atTop_nhds_zero_nat
    (∑ k ∈ range J, ((F k).card : ℝ))).eventually_lt_const (half_pos hε)
  filter_upwards [hhead, eventually_ge_atTop J, eventually_gt_atTop (0 : ℕ)] with X hsmall hJX hX
  exact (partialDensity_iUnion_blocks_le hF hJX hX).trans_lt (by linarith)

end ErdosSwarm.Erdos955
