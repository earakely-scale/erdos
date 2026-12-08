import ErdosSwarm.Erdos39BoundedDifferences
import Mathlib.Algebra.BigOperators.Field

/-!
# A common sparse four-adic prefix for a finite family

Count each member of each set separately, allowing overlaps. At a fixed
cutoff Cauchy–Schwarz bounds the square of this total by the number of
sets times the sum of their squared counts. Summing over the four-adic
cutoffs lets us use the short differences within each set. Taking the least
normalized total then gives one cutoff for the whole family.
-/

namespace ErdosSwarm.Erdos39

open Finset
open Erdos530Gap (differenceStarts)

/-- The sum over scales counts a shared element once for each set containing it.
Only differences within the individual sets occur on the right. -/
theorem sum_sq_pow_four_family_prefixes_le_difference_sum {r : ℕ}
    (S : Fin r → Finset ℕ) (m : ℕ) :
    ∑ j ∈ range (m + 1), ((∑ i, (S i ∩ Icc 1 (4 ^ (m + j))).card : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ j ≤
      ((4 * r * (r * 4 ^ m + 3 * ∑ i, ∑ d ∈ Ico 1 (4 ^ m),
        (differenceStarts (S i) d).card) : ℕ) : ℝ) := by
  let p (i : Fin r) (j : ℕ) : ℝ := (S i ∩ Icc 1 (4 ^ (m + j))).card
  let D (i : Fin r) : ℕ := ∑ d ∈ Ico 1 (4 ^ m), (differenceStarts (S i) d).card
  have hcs (j : ℕ) : (∑ i, p i j) ^ 2 ≤ (r : ℝ) * ∑ i, (p i j) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => p i j)
  have hsingle (i : Fin r) : ∑ j ∈ range (m + 1), (p i j) ^ 2 / (4 : ℝ) ^ j ≤
      4 * ((4 : ℝ) ^ m + 3 * D i) := by
    simpa only [p, D, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      sum_sq_pow_four_prefixes_le_difference_sum (S i) m
  simp only [Nat.cast_sum]
  change (∑ j ∈ range (m + 1), (∑ i, p i j) ^ 2 / (4 : ℝ) ^ j) ≤
    ((4 * r * (r * 4 ^ m + 3 * ∑ i, D i) : ℕ) : ℝ)
  calc
    _ ≤ ∑ j ∈ range (m + 1), ((r : ℝ) * ∑ i, (p i j) ^ 2) / (4 : ℝ) ^ j :=
      sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcs j) (by positivity)
    _ = (r : ℝ) * ∑ i, ∑ j ∈ range (m + 1), (p i j) ^ 2 / (4 : ℝ) ^ j := by
      simp_rw [mul_div_assoc, sum_div]
      rw [← mul_sum, sum_comm]
    _ ≤ (r : ℝ) * ∑ i, 4 * ((4 : ℝ) ^ m + 3 * D i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsingle i) (Nat.cast_nonneg r)
    _ = _ := by
      push_cast
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- One four-adic cutoff controls the total of all prefix counts, with a bound
in terms of the total number of starts of internal differences below `4^m`. -/
theorem exists_sparse_pow_four_family_prefix_of_difference_sum {r : ℕ}
    (S : Fin r → Finset ℕ) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (∑ i, (S i ∩ Icc 1 (4 ^ (m + j))).card) ^ 2 ≤
      4 * r * (r * 4 ^ m + 3 * ∑ i, ∑ d ∈ Ico 1 (4 ^ m),
        (differenceStarts (S i) d).card) * 4 ^ j :=
  exists_pow_four_scale_of_sum_sq_le _ (sum_sq_pow_four_family_prefixes_le_difference_sum S m)

/-- If each short positive difference has at most `g` starts in each set,
one cutoff bounds the total prefix count for the entire family. -/
theorem exists_sparse_pow_four_family_prefix_of_bounded_differences {r : ℕ}
    (S : Fin r → Finset ℕ) (g m : ℕ)
    (h : ∀ i d, 1 ≤ d → d < 4 ^ m → (differenceStarts (S i) d).card ≤ g) :
    ∃ j ≤ m, (m + 1) * (∑ i, (S i ∩ Icc 1 (4 ^ (m + j))).card) ^ 2 ≤
      4 * r ^ 2 * (3 * g + 1) * 4 ^ (m + j) := by
  have hsum : (∑ i, ∑ d ∈ Ico 1 (4 ^ m), (differenceStarts (S i) d).card) ≤ r * (4 ^ m * g) := calc
    _ ≤ ∑ _i : Fin r, ∑ _d ∈ Ico 1 (4 ^ m), g :=
      sum_le_sum fun i _ => sum_le_sum fun d hd => h i d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
    _ ≤ _ := by
      simp only [sum_const, Nat.card_Ico, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_left r (Nat.mul_le_mul_right g (Nat.sub_le _ _))
  obtain ⟨j, hj, hprefix⟩ := exists_sparse_pow_four_family_prefix_of_difference_sum S m
  refine ⟨j, hj, hprefix.trans ?_⟩
  calc
    _ ≤ 4 * r * (r * 4 ^ m + 3 * (r * (4 ^ m * g))) * 4 ^ j := by gcongr
    _ = _ := by rw [pow_add]; ring

end ErdosSwarm.Erdos39
