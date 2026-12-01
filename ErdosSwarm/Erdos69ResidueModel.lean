import ErdosSwarm.Erdos69ResidueCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic

/-!
# Mixed moments of residue functions on a finite interval

The difference from independent residues is bounded by the product of the
local absolute sums, divided by the length of the interval.
-/

namespace ErdosSwarm.Erdos69

open Finset

/-- A natural number's representative in the residues modulo a positive integer. -/
def residueFin (n p : ℕ) (hp : 0 < p) : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩

private theorem abs_count_residue_tuple {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpair : Pairwise fun i j ↦ (p i).Coprime (p j))
    (r : ∀ i, Fin (p i)) (M : ℕ) :
    |(((range M).filter fun t ↦ (fun i ↦ residueFin t (p i) (hp i)) = r).card : ℝ) -
        (M : ℝ) / (∏ i, p i)| ≤ 1 := by
  classical
  let l := (univ : Finset ι).toList
  have hlist : l.Pairwise (fun i j ↦ (p i).Coprime (p j)) :=
    (nodup_toList _).pairwise_of_forall_ne (fun i _ j _ hij ↦ hpair hij)
  have h := abs_card_joint_modEq_sub_div_le l p (fun i ↦ (r i).val) hlist
    (fun i _ ↦ hp i) M
  have hprod : (l.map p).prod = ∏ i, p i := by
    simp [l]
  rw [hprod] at h
  convert h using 5
  ext t
  simp only [mem_filter, l, mem_toList, mem_univ, true_implies]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp [residueFin, Nat.ModEq, Nat.mod_eq_of_lt (r i).isLt, Fin.ext_iff]

/-- The average of a product of local residue functions approximates the independent product. -/
theorem norm_residue_moment_sub_prod_le {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpair : Pairwise fun i j ↦ (p i).Coprime (p j))
    (z : (i : ι) → Fin (p i) → ℂ) {M : ℕ} (hM : 0 < M) :
    ‖(∑ t ∈ range M, ∏ i, z i (residueFin t (p i) (hp i))) / (M : ℂ) -
      ∏ i, (∑ r, z i r) / (p i : ℂ)‖ ≤ (∏ i, ∑ r, ‖z i r‖) / (M : ℝ) := by
  classical
  let T := (univ : Finset ((i : ι) → Fin (p i)))
  let f (r : (i : ι) → Fin (p i)) : ℂ := ∏ i, z i (r i)
  let g (t : ℕ) (i : ι) : Fin (p i) := residueFin t (p i) (hp i)
  let n (r : (i : ι) → Fin (p i)) : ℕ := ((range M).filter fun t ↦ g t = r).card
  let N : ℕ := ∏ i, p i
  have hsum : (∑ t ∈ range M, f (g t)) = ∑ r ∈ T, (n r : ℂ) * f r := by
    simp_rw [n, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_mul, one_mul,
      sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    simp [T, sum_ite_eq, f]
  have hprod : (∏ i, (∑ r, z i r) / (p i : ℂ)) = (∑ r ∈ T, f r) / (N : ℂ) := by
    rw [prod_div_distrib, Fintype.prod_sum]
    simp [T, f, N]
  change ‖(∑ t ∈ range M, f (g t)) / (M : ℂ) - _‖ ≤ _
  rw [hsum, hprod, ← mul_div_cancel_left₀ ((∑ r ∈ T, f r) / (N : ℂ))
    (show (M : ℂ) ≠ 0 by exact_mod_cast hM.ne')]
  rw [← sub_div, sum_div, mul_sum, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  calc
    _ ≤ ∑ r ∈ T, ‖(n r : ℂ) * f r - (M : ℂ) * (f r / (N : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ T, ‖f r‖ := by
      apply sum_le_sum
      intro r _
      rw [← mul_div_assoc, mul_comm (M : ℂ), mul_div_assoc, mul_comm (f r), ← sub_mul, norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      have h := abs_count_residue_tuple p hp hpair r M
      have he : (n r : ℂ) - (M : ℂ) / (N : ℂ) =
          (((n r : ℝ) - (M : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      exact h
    _ = _ := by simp only [f, norm_prod, Fintype.prod_sum, T]

end ErdosSwarm.Erdos69
