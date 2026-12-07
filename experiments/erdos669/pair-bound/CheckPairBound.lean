import ErdosSwarm

/-! Root-import checks for the pair identity and the two upper bounds in Erdős #669. -/

open EuclideanGeometry Filter
open scoped Finset Topology
open ErdosSwarm.Erdos669

namespace CheckErdos669PairBound

example (S : Finset ℝ²) :
    ∑ r ∈ Finset.Icc 2 S.card, r.choose 2 * (linesWithPointsFor r (S : Set ℝ²)).ncard =
      S.card.choose 2 :=
  sum_choose_two_mul_ncard_linesWithPointsFor S

example (S : Finset ℝ²) (k : ℕ) :
    k.choose 2 * (_root_.Erdos669.linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard ≤
      S.card.choose 2 :=
  choose_two_mul_ncard_linesWithAtLeastPointsFor_le S k

example (k n : ℕ) (hk : 2 ≤ k) :
    k.choose 2 * _root_.Erdos669.maxLinesAtLeast k n ≤ n.choose 2 :=
  choose_two_mul_maxLinesAtLeast_le hk n

example (k n : ℕ) (hk : 2 ≤ k) :
    (_root_.Erdos669.maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) :=
  ErdosSwarm.Results.erdos_669_variants_upper_bound k n hk

example (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ ↦ (_root_.Erdos669.maxLinesAtLeast k n : ℝ) / (n : ℝ)^2)
      atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
  ErdosSwarm.Results.erdos_669_variants_limit_le k hk L hL

example (k : ℕ) (hk : 2 ≤ k) : _root_.Erdos669.maxLinesAtLeast k 0 = 0 := by
  have h := choose_two_mul_maxLinesAtLeast_le hk 0
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h)).resolve_left (Nat.choose_pos hk).ne'

example (k : ℕ) (hk : 2 ≤ k) : _root_.Erdos669.maxLinesAtLeast k 1 = 0 := by
  have h := choose_two_mul_maxLinesAtLeast_le hk 1
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h)).resolve_left (Nat.choose_pos hk).ne'

example : _root_.Erdos669.maxLinesAtLeast 3 7 ≤ 7 := by
  have h := choose_two_mul_maxLinesAtLeast_le (k := 3) (by decide) 7
  change 3 * _ ≤ 21 at h
  omega

private noncomputable def point (i : ℕ) : ℝ² := !₂[(i : ℝ), 0]

private theorem point_injective : Function.Injective point := by
  intro i j hij
  have h : (i : ℝ) = j := congrArg (fun p : ℝ² ↦ p 0) hij
  exact_mod_cast h

private noncomputable def fourPoints : Finset ℝ² := (Finset.range 4).image point

private theorem card_fourPoints : fourPoints.card = 4 := by
  rw [fourPoints, Finset.card_image_of_injective _ point_injective, Finset.card_range]

private noncomputable def axis := line[ℝ, point 0, point 1]

private theorem fourPoints_subset_axis : (fourPoints : Set ℝ²) ⊆ (axis : Set ℝ²) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(i : ℝ), ?_⟩
  ext j
  fin_cases j <;> simp [point, AffineMap.lineMap_apply_module']

private theorem four_point_line : linesWithPointsFor 4 (fourPoints : Set ℝ²) = {axis} := by
  ext L
  constructor
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
    exact Set.mem_singleton_iff.mpr
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (fourPoints_subset_axis hp) (fourPoints_subset_axis hq) hpq)
  · intro hL
    rw [Set.mem_singleton_iff] at hL
    subst L
    refine ⟨⟨point 0, ?_, point 1, ?_, point_injective.ne zero_ne_one, rfl⟩, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by decide))
    · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by decide))
    · rw [Set.inter_eq_right.mpr fourPoints_subset_axis, Set.ncard_coe_finset, card_fourPoints]

/-- One four-point line accounts for all six pairs. -/
example :
    (4 : ℕ).choose 2 * (linesWithPointsFor 4 (fourPoints : Set ℝ²)).ncard = 6 := by
  rw [four_point_line, Set.ncard_singleton, mul_one]
  decide

end CheckErdos669PairBound

#print axioms ErdosSwarm.Erdos669.sum_choose_two_mul_ncard_linesWithPointsFor
#print axioms ErdosSwarm.Erdos669.choose_two_mul_ncard_linesWithAtLeastPointsFor_le
#print axioms ErdosSwarm.Erdos669.choose_two_mul_maxLinesAtLeast_le
#print axioms ErdosSwarm.Results.erdos_669_variants_upper_bound
#print axioms ErdosSwarm.Results.erdos_669_variants_limit_le
