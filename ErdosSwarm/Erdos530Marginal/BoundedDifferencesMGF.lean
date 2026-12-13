import ErdosSwarm.Erdos530Marginal.Defs
import ErdosSwarm.Erdos530Marginal.SquaredMarginals

/-!
# Exponential moments for bounded differences on the Bernoulli cube

Conditioning on one site replaces a statistic by the average of its two restrictions.
The average still changes by at most one on every remaining site. Hoeffding's lemma
charges at most `exp (t² / 8)` for the exposed bit, yielding the moment estimate used
in concentration brief C of the Erdős #530 marginal plan.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

private theorem bern_insert_mix {v : ℕ} {U : Finset ℕ} (hv : v ∉ U) (b : ℝ)
    (f : Finset ℕ → ℝ) :
    bern (insert v U) b f =
      bern U b (fun S => (1 - b) * f S + b * f (insert v S)) := by
  unfold bern
  rw [sum_powerset_insert hv, card_insert_of_notMem hv, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hSU := mem_powerset.mp hS
  have hvS : v ∉ S := fun h => hv (hSU h)
  have hcard := card_le_card hSU
  rw [card_insert_of_notMem hvS, Nat.add_sub_add_right,
    show U.card + 1 - S.card = (U.card - S.card) + 1 by omega, pow_succ, pow_succ]
  ring

private theorem bern_mul_const (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) (c : ℝ) :
    bern U b (fun S => f S * c) = bern U b f * c := by
  simp only [bern, sum_mul, mul_assoc]

/-- Hoeffding's lemma for the two values of one site, with an arbitrary common center. -/
private theorem two_point_exp_le {b x y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hxy : |y - x| ≤ 1) (t c : ℝ) :
    (1 - b) * Real.exp (t * (x - c)) + b * Real.exp (t * (y - c)) ≤
      Real.exp (t * ((1 - b) * x + b * y - c)) * Real.exp (t ^ 2 / 8) := by
  let p : unitInterval := ⟨b, hb0, hb1⟩
  let X (i : Bool) : ℝ := if i then y else x
  let m := (1 - b) * x + b * y
  have hmean : ∫ i, X i ∂bernoulliMeasure true false p = m := by
    simp [integral_bernoulliMeasure, X, p, m, add_comm]
  have hrange : ∀ᵐ i ∂bernoulliMeasure true false p,
      X i ∈ Set.Icc (min x y) (min x y + 1) := by
    apply ae_of_all
    intro i
    have hmax : max x y ≤ min x y + 1 := by linarith only [max_sub_min_eq_abs x y, hxy]
    cases i
    · exact ⟨min_le_left _ _, (le_max_left _ _).trans hmax⟩
    · exact ⟨min_le_right _ _, (le_max_right _ _).trans hmax⟩
  have h := (hasSubgaussianMGF_of_mem_Icc
    (Measurable.of_discrete (f := X)).aemeasurable hrange).mgf_le t
  have hcenter : (1 - b) * Real.exp (t * (x - m)) + b * Real.exp (t * (y - m)) ≤
      Real.exp (t ^ 2 / 8) := by
    rw [mgf, hmean, integral_bernoulliMeasure] at h
    norm_num [X, p, smul_eq_mul] at h
    rw [add_comm]
    exact h.trans_eq (congrArg Real.exp (by ring))
  have shift (z : ℝ) : Real.exp (t * (z - c)) =
      Real.exp (t * (m - c)) * Real.exp (t * (z - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [shift x, shift y]
  calc
    _ = Real.exp (t * (m - c)) *
        ((1 - b) * Real.exp (t * (x - m)) + b * Real.exp (t * (y - m))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcenter (Real.exp_nonneg _)

/-- A statistic changing by at most one at each site has centered exponential moment at
most `exp (|U| t² / 8)` under independent Bernoulli retention. -/
theorem bounded_differences_mgf (U : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ S ⊆ U, ∀ v ∈ U, |f (insert v S) - f (S.erase v)| ≤ 1) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (t : ℝ) :
    bern U b (fun S => Real.exp (t * (f S - bern U b f))) ≤
      Real.exp ((U.card : ℝ) * t ^ 2 / 8) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [bern]
  | @insert v U hv ih =>
    let g (S : Finset ℕ) := (1 - b) * f S + b * f (insert v S)
    have hmean : bern (insert v U) b f = bern U b g := bern_insert_mix hv b f
    have hg : ∀ S ⊆ U, ∀ w ∈ U, |g (insert w S) - g (S.erase w)| ≤ 1 := by
      intro S hS w hw
      have hwv : w ≠ v := ne_of_mem_of_not_mem hw hv
      have hw' : w ∈ insert v U := mem_insert_of_mem hw
      have h0 := hf S (hS.trans (subset_insert v U)) w hw'
      have h1 := hf (insert v S) (insert_subset_insert v hS) w hw'
      rw [insert_comm w v, erase_insert_of_ne hwv.symm] at h1
      have havg := convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1 (abs_le.mp h0) (abs_le.mp h1)
        (sub_nonneg.mpr hb1) hb0 (sub_add_cancel 1 b)
      calc
        _ = |(1 - b) * (f (insert w S) - f (S.erase w)) +
              b * (f (insert v (insert w S)) - f (insert v (S.erase w)))| := by
          congr 1
          dsimp [g]
          ring
        _ ≤ 1 := abs_le.mpr havg
    rw [hmean, bern_insert_mix hv]
    calc
      _ ≤ bern U b (fun S => Real.exp (t * (g S - bern U b g)) * Real.exp (t ^ 2 / 8)) := by
        apply bern_mono U hb0 hb1
        intro S hS
        have h := hf S (hS.trans (subset_insert v U)) v (mem_insert_self v U)
        rw [erase_eq_of_notMem (fun h => hv (hS h))] at h
        exact two_point_exp_le hb0 hb1 h t (bern U b g)
      _ = bern U b (fun S => Real.exp (t * (g S - bern U b g))) * Real.exp (t ^ 2 / 8) :=
        bern_mul_const _ _ _ _
      _ ≤ Real.exp ((U.card : ℝ) * t ^ 2 / 8) * Real.exp (t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right (ih g hg) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
        congr 1
        ring

end ErdosSwarm.Erdos530Marginal
