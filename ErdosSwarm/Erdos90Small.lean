import ErdosSwarm.Erdos1084Line
import FormalConjectures.ErdosProblems.«90»

/-!
# Erdős #90: small values of the unit-distance function

FC's `Erdos90.maxUnitDistances n` is `u(n)`, the largest number of unit distances among `n`
points of the plane (an `sSup` over `n`-point sets). This file proves the basic API and the first
two values.

* `unitDistNum_eq_choose_two`: a set whose distinct points are all at distance `1` has
  `C(#s, 2)` unit pairs (in any metric space);
* `maxUnitDistances_le_choose`: `u(n) ≤ C(n, 2)`;
* `le_maxUnitDistances`: every finite set `s` of the plane gives `unitDistNum s ≤ u(#s)`;
* `maxUnitDistances_two`, `maxUnitDistances_three`: `u(2) = 1` and `u(3) = 3`, attained by
  `(0, 0)`, `(1, 0)` and the equilateral triangle with third vertex `(1/2, √3/2)`.
-/

namespace ErdosSwarm.Erdos90Small

open Finset Real
open scoped EuclideanGeometry

/-- A set whose distinct points are pairwise at distance `1` has `C(#s, 2)` unit pairs. -/
theorem unitDistNum_eq_choose_two {X : Type*} [MetricSpace X] (s : Finset X)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = 1) : unitDistNum s = (#s).choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag]
  unfold unitDistNum
  congr 1
  ext z
  induction z using Sym2.ind with
  | h a b =>
  rw [mem_filter, Finset.mk_mem_sym2_iff, ErdosSwarm.Erdos1084.dist_out_mk, mem_image]
  constructor
  · rintro ⟨⟨ha, hb⟩, hd⟩
    refine ⟨(a, b), mem_offDiag.2 ⟨ha, hb, fun hab => ?_⟩, rfl⟩
    change a = b at hab
    rw [hab, dist_self] at hd
    exact zero_ne_one hd
  · rintro ⟨⟨c, d⟩, hcd, he⟩
    obtain ⟨hc, hd, hne⟩ := mem_offDiag.1 hcd
    change s(c, d) = s(a, b) at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨hc, hd⟩, h c hc d hd hne⟩
    · exact ⟨⟨hd, hc⟩, h d hd c hc (Ne.symm hne)⟩

/-- `u(n) ≤ C(n, 2)`. -/
theorem maxUnitDistances_le_choose (n : ℕ) : Erdos90.maxUnitDistances n ≤ n.choose 2 := by
  unfold Erdos90.maxUnitDistances
  refine csSup_le' ?_
  rintro _ ⟨s, rfl, rfl⟩
  exact unitDistNum_le_choose_two s

/-- Every finite set of the plane gives a lower bound for `u`. -/
theorem le_maxUnitDistances (s : Finset ℝ²) : unitDistNum s ≤ Erdos90.maxUnitDistances #s :=
  le_csSup (Erdos90.unitDistanceCounts_BddAbove _) ⟨s, rfl, rfl⟩

/-- The distance between two points given by `!₂`. -/
theorem dist_vec2 (a b c d : ℝ) :
    dist (!₂[a, b] : ℝ²) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem dist_ab : dist (!₂[0, 0] : ℝ²) !₂[1, 0] = 1 := by
  rw [dist_vec2, Real.sqrt_eq_one]
  norm_num

theorem dist_ac : dist (!₂[0, 0] : ℝ²) !₂[1 / 2, √3 / 2] = 1 := by
  rw [dist_vec2, Real.sqrt_eq_one]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

theorem dist_bc : dist (!₂[1, 0] : ℝ²) !₂[1 / 2, √3 / 2] = 1 := by
  rw [dist_vec2, Real.sqrt_eq_one]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

theorem ne_of_dist_eq_one {x y : ℝ²} (h : dist x y = 1) : x ≠ y := by
  rintro rfl
  rw [dist_self] at h
  norm_num at h

/-- `u(2) = 1`. -/
theorem maxUnitDistances_two : Erdos90.maxUnitDistances 2 = 1 := by
  refine le_antisymm ((maxUnitDistances_le_choose 2).trans (by decide)) ?_
  have hcard : #({!₂[0, 0], !₂[1, 0]} : Finset ℝ²) = 2 := card_pair (ne_of_dist_eq_one dist_ab)
  have h1 := unitDistNum_eq_choose_two ({!₂[0, 0], !₂[1, 0]} : Finset ℝ²) (by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact dist_ab
    · rw [dist_comm]; exact dist_ab
    · exact absurd rfl hxy)
  have h2 := le_maxUnitDistances ({!₂[0, 0], !₂[1, 0]} : Finset ℝ²)
  rw [hcard] at h1 h2
  rw [h1] at h2
  simpa using h2

/-- `u(3) = 3`. -/
theorem maxUnitDistances_three : Erdos90.maxUnitDistances 3 = 3 := by
  refine le_antisymm ((maxUnitDistances_le_choose 3).trans (by decide)) ?_
  have hcard : #({!₂[0, 0], !₂[1, 0], !₂[1 / 2, √3 / 2]} : Finset ℝ²) = 3 :=
    card_eq_three.2 ⟨_, _, _, ne_of_dist_eq_one dist_ab, ne_of_dist_eq_one dist_ac,
      ne_of_dist_eq_one dist_bc, rfl⟩
  have h1 := unitDistNum_eq_choose_two
    ({!₂[0, 0], !₂[1, 0], !₂[1 / 2, √3 / 2]} : Finset ℝ²) (by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact dist_ab
      | exact dist_ac
      | exact dist_bc
      | (rw [dist_comm]; exact dist_ab)
      | (rw [dist_comm]; exact dist_ac)
      | (rw [dist_comm]; exact dist_bc))
  have h2 := le_maxUnitDistances ({!₂[0, 0], !₂[1, 0], !₂[1 / 2, √3 / 2]} : Finset ℝ²)
  rw [hcard] at h1 h2
  rw [h1] at h2
  simpa using h2

end ErdosSwarm.Erdos90Small
