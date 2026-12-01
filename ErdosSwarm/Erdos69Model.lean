import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Contraction of a local residue average for Erdős problem 69

Each occupied residue contributes one phase. A distinguished nontrivial phase
paired with an unoccupied residue gives a decrease in the norm.
-/

namespace ErdosSwarm.Erdos69

open Finset

/-- Uniform average over the residues of a modulus. -/
noncomputable def localAverage {p : ℕ} (z : Fin p → ℂ) : ℂ := (∑ r, z r) / (p : ℂ)

theorem norm_localAverage_le {p : ℕ} (z : Fin p → ℂ) (hz : ∀ r, ‖z r‖ ≤ 1) :
    ‖localAverage z‖ ≤ 1 := by
  by_cases hp : p = 0
  · subst p
    simp [localAverage]
  have hpR : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [localAverage, norm_div, Complex.norm_natCast, div_le_iff₀ hpR]
  calc
      _ ≤ ∑ r, ‖z r‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin p, (1 : ℝ) := sum_le_sum fun r _ ↦ hz r
      _ = _ := by simp


/-- A unit phase separated from one gives an explicit contraction. -/
theorem sq_norm_sub_one_le_four_mul_defect {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 - u‖ ^ 2 ≤ 4 * (2 - ‖1 + u‖) := by
  have hp := parallelogram_law_with_norm ℝ (1 : ℂ) u
  simp only [norm_one, hu, one_pow] at hp
  nlinarith [sq_nonneg (2 - ‖1 + u‖)]

/-- Independent local factors multiply their exponential contraction bounds. -/
theorem norm_prod_le_exp_neg_of_local_defect {ι : Type*} (S : Finset ι)
    (f : ι → ℂ) (d : ι → ℝ) (h : ∀ i ∈ S, ‖f i‖ ≤ 1 - d i) :
    ‖∏ i ∈ S, f i‖ ≤ Real.exp (-∑ i ∈ S, d i) := by
  rw [norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun i _ ↦ norm_nonneg _)
  intro i hi
  exact (h i hi).trans (by linarith [Real.add_one_le_exp (- d i)])

end ErdosSwarm.Erdos69
