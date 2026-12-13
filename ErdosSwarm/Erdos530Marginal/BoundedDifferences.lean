import ErdosSwarm.Erdos530Marginal.BoundedDifferencesMGF

/-!
# Bounded differences on the Bernoulli cube (brief C of the Erdős #530 marginal plan)

If `f` changes by at most one when a site of `U` is added or removed, then under independent
Bernoulli(`b`) retention `P[f ≥ E f + t] ≤ exp(-2t²/|U|)` for every `t ≥ 0`.

For nonempty `U` the event indicator is at most `exp(s (f - E f - t))` with `s = 4t/|U| ≥ 0`,
and the companion moment bound `bounded_differences_mgf` (brief C1) bounds the centered moment
by `exp(|U| s² / 8)`. Since `|U| s²/8 - s t = -2t²/|U|`, the bound follows. For `U = ∅` the
right side is `exp 0 = 1` (division by zero is zero in Lean), which bounds every indicator.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset
open scoped Classical

/-- `bern U b` commutes with multiplication by a constant on the right. -/
theorem bern_mul_right (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) (c : ℝ) :
    bern U b (fun S => f S * c) = bern U b f * c := by
  simp only [bern, sum_mul, mul_assoc]

/-- A Bernoulli expectation of a `0`/`1` indicator is at most one. -/
theorem bern_indicator_le_one (U : Finset ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : Finset ℕ → Prop) [DecidablePred P] :
    bern U b (fun S => if P S then 1 else 0) ≤ 1 := by
  calc
    _ ≤ bern U b (fun _ => 1) := bern_mono U hb0 hb1 fun S _ => by split_ifs <;> norm_num
    _ = 1 := by simp [bern, sum_pow_mul_eq_add_pow]

/-- **Brief C.** McDiarmid's bounded-differences inequality on the Bernoulli cube, with the
exact statement of `Plan.lean`. -/
theorem bounded_differences (U : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ S ⊆ U, ∀ v ∈ U, |f (insert v S) - f (S.erase v)| ≤ 1) {b t : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (ht : 0 ≤ t) :
    bern U b (fun S => if bern U b f + t ≤ f S then 1 else 0) ≤
      Real.exp (-2 * t ^ 2 / U.card) := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simpa using bern_indicator_le_one ∅ hb0 hb1 (fun S => bern ∅ b f + t ≤ f S)
  have hn : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  set n : ℝ := (U.card : ℝ) with hn_def
  set s : ℝ := 4 * t / n with hs_def
  have hs : 0 ≤ s := div_nonneg (by linarith) hn.le
  set μ := bern U b f
  calc
    _ ≤ bern U b (fun S => Real.exp (s * (f S - μ)) * Real.exp (-(s * t))) := by
      apply bern_mono U hb0 hb1
      intro S _
      rw [← Real.exp_add]
      split_ifs with h
      · exact Real.one_le_exp (by nlinarith)
      · exact (Real.exp_pos _).le
    _ = bern U b (fun S => Real.exp (s * (f S - μ))) * Real.exp (-(s * t)) :=
      bern_mul_right _ _ _ _
    _ ≤ Real.exp (n * s ^ 2 / 8) * Real.exp (-(s * t)) :=
      mul_le_mul_of_nonneg_right (bounded_differences_mgf U f hf hb0 hb1 s)
        (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / n) := by
      rw [← Real.exp_add]
      congr 1
      rw [hs_def]
      field_simp
      ring

end ErdosSwarm.Erdos530Marginal
