import ErdosSwarm.Erdos30LinearWeights

/-!
# A lower bound for the size of a thickened Sidon set

Interpolate between the uniform window and the decreasing ramp of
`experiments/erdos30/b3_slack/NOTES.md`. Using the rank in the thickening
lets one count an arbitrary union of intervals with one energy estimate.
For the uniform case and two intervals compare Cintioli, arXiv:2612.00687,
§10. This is a finite estimate toward Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset
open scoped Pointwise

/-- The weights are `1/(T+1) + u*(T-2*i)/((T+1)*(T+2))` over the reals.
The centered term has zero sum, so the first moment changes linearly
with the tilt while the squared norm changes quadratically. -/
private theorem tilted_window (T : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ p : ℕ → ℝ, (∀ i ≤ T, 0 ≤ p i) ∧
      (∑ i ∈ range (T+1), p i) = 1 ∧
      (∑ i ∈ range (T+1), (i : ℝ) * p i) = T/2 - u*T/6 ∧
      (∑ i ∈ range (T+1), p i ^ 2) ≤ (1+u^2/3)/(T+1) := by
  have hi : ∑ i ∈ range (T+1), (i : ℝ) = T*(T+1)/2 := by
    induction T with
    | zero => norm_num
    | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
  have hs : ∑ i ∈ range (T+1), (i : ℝ)^2 = T*(T+1)*(2*T+1)/6 := by
    clear hi
    induction T with
    | zero => norm_num
    | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
  let a := (T : ℝ)+2+u*T
  let b := 2*u
  let c := 1/(((T : ℝ)+1)*(T+2))
  refine ⟨fun i => (a-i*b)*c, fun i h => mul_nonneg ?_ (by unfold c; positivity),
    ?_, ?_, ?_⟩
  · have h' : (i : ℝ) ≤ T := by exact_mod_cast h
    unfold a b
    linarith [mul_le_mul_of_nonneg_left h' hu,
      mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) T)]
  · rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, ← sum_mul, hi]
    unfold a b c
    push_cast
    field_simp
    ring
  · simp only [← mul_assoc, ← sum_mul, mul_sub, ← pow_two]
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hi, hs]
    unfold a b c
    field_simp
    ring
  · simp only [mul_pow, ← sum_mul, sub_sq]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      card_range, ← mul_sum, ← sum_mul, hi, hs]
    unfold a b c
    push_cast
    field_simp
    nlinarith only [sq_nonneg u, mul_nonneg (sq_nonneg u) (Nat.cast_nonneg (α := ℝ) T)]

/-- Write J for the number of positions reached by windows of length T+1.
For J ≤ k² the tilt gives a gain of uT/3 at a quadratic cost in u. -/
theorem sidon_thickening {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    (hne : A.Nonempty) (T : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let J : ℝ := (A + range (T+1)).card
    let k : ℝ := A.card
    J ≤ k^2 → k^2 + u*T/3 ≤ J + k*(J+T)*((1+u^2/3)/(T+1)) := by
  intro J k hJ
  let X := A + range (T+1)
  have hX (a) (ha : a ∈ A) (i) (hi : i ≤ T) : a+i ∈ X :=
    mem_add.mpr ⟨a,ha,i,mem_range.mpr (by omega),rfl⟩
  have hcard : T+1 ≤ X.card := by
    simpa only [card_range] using card_le_card_add_left (t := range (T+1)) hne
  have hj : 0 < J := Nat.cast_pos.mpr (by change 0 < X.card; omega)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have ht : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  let D := J + u*T/3
  have hd : J ≤ D := le_add_of_nonneg_right (by positivity)
  have hdp := hj.trans_le hd
  let E := k*(J+T)*((1+u^2/3)/(T+1))
  have he : 0 ≤ E := by unfold E; positivity
  obtain ⟨p,hp,hm,hμ,hs⟩ := tilted_window T hu hu'
  have hb := linear_weight_bound_on hX (by omega) hS p hp hm
  change k^2 * (J+T-2*_)^2 ≤ J^2 * (J+T-2*_ + k*(J+T)*_) at hb
  rw [hμ, show J+T-2*((T : ℝ)/2-u*T/6) = D by unfold D; ring] at hb
  -- Divide by D, using J ≤ D only on the energy term.
  have h : k^2*D ≤ J*(J+E) := by
    apply le_of_mul_le_mul_right _ hdp
    calc
      _ = k^2*D^2 := by ring
      _ ≤ J^2*(D+E) := hb.trans (by unfold E; gcongr)
      _ ≤ J^2*D+J*D*E := by rw [mul_add, sq]; gcongr
      _ = _ := by ring
  -- The gain is multiplied by k², so replacing that factor by J suffices.
  apply le_of_mul_le_mul_left _ hj
  unfold D at h
  change J * _ ≤ J * (J + E)
  linarith only [h, mul_le_mul_of_nonneg_right hJ (show 0 ≤ u*T/3 by positivity)]

end ErdosSwarm.Erdos30
