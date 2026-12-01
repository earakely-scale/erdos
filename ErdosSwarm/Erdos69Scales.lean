import ErdosSwarm.Erdos69Reduction
import ErdosSwarm.Erdos69PrimeHarmonic

/-!
# Cutoffs for the Erdős 69 phase comparison

The dilation cutoff is exponential in the pattern size. The prime cutoff
is double exponential, with room for both the CRT moments and a long
interval of collision-free primes.
-/

namespace ErdosSwarm.Erdos69

open Filter Finset
open scoped Topology

def patternScale (m : ℕ) : ℕ := 64 ^ m
def dilationCutoff (m : ℕ) : ℕ := 2 ^ patternScale m
def momentOrder (m : ℕ) : ℕ := (patternScale m) ^ 3
def primeCutoff (m : ℕ) : ℕ := 2 ^ (2 ^ momentOrder m)
def collisionCutoff (m : ℕ) : ℕ := 2 ^ (2 ^ (patternScale m) ^ 2)
def progressionLength (m : ℕ) : ℕ := (primeCutoff m) ^ (4 * momentOrder m)
def directionCutoff (m : ℕ) : ℕ := 16 * momentOrder m * 2 ^ momentOrder m

private theorem linear_le_two_pow {n : ℕ} (hn : 8 ≤ n) : 16 * n + 4 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 8 + (k + 1) = (8 + k) + 1 by omega, pow_succ]
    have hi := ih (by omega)
    omega

private theorem eighteen_mul_le_scale {m : ℕ} (hm : 0 < m) : 18 * m ≤ patternScale m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero => decide
  | succ k ih =>
    rw [patternScale, pow_succ]
    unfold patternScale at ih
    omega

theorem patternScales_order {m : ℕ} (hm : 0 < m) :
    49 ^ m ≤ dilationCutoff m ∧ 1 < dilationCutoff m ∧
      1 < collisionCutoff m ∧ collisionCutoff m ≤ primeCutoff m ∧
      primeCutoff m ≤ progressionLength m ∧
      6 * m + 1 < directionCutoff m := by
  have hS : 64 ≤ patternScale m := by
    exact (pow_one 64 ▸ Nat.pow_le_pow_right (by decide : 0 < 64) hm)
  have hF : patternScale m ≤ momentOrder m := by
    unfold momentOrder
    nth_rw 1 [← pow_one (patternScale m)]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hU : patternScale m ^ 2 ≤ momentOrder m := by
    unfold momentOrder
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hP : patternScale m ≤ dilationCutoff m := (Nat.lt_two_pow_self).le
  have hY : 1 < primeCutoff m :=
    one_lt_pow₀ (by decide) (by positivity : 2 ^ momentOrder m ≠ 0)
  refine ⟨(Nat.pow_le_pow_left (by decide : 49 ≤ 64) m).trans hP, by omega, ?_, ?_, ?_, ?_⟩
  · unfold collisionCutoff
    exact one_lt_pow₀ (by decide) (by positivity)
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hU)
  · unfold progressionLength
    nth_rw 1 [← pow_one (primeCutoff m)]
    exact Nat.pow_le_pow_right hY.le (by omega)
  · have hmul := eighteen_mul_le_scale hm
    have hdir : momentOrder m ≤ directionCutoff m := by
      unfold directionCutoff
      have hpos : 1 ≤ 2 ^ momentOrder m := Nat.one_le_pow _ _ (by decide)
      nlinarith
    omega

theorem patternScale_modulus_pos (m : ℕ) : 0 < patternModulus m (dilationCutoff m) := by
  unfold patternModulus
  exact prod_pos fun i _ ↦ patternDilation_pos m _ i

/-- The collisions of distinct shifts and the prime factors of the step are below the cutoff. -/
theorem patternScales_size {m x : ℕ} (hm : 0 < m)
    (hx : x < patternModulus m (dilationCutoff m) *
      (primorial (dilationCutoff m) * (6 * m * 49 ^ m) + 2)) :
    patternModulus m (dilationCutoff m) ≤ collisionCutoff m ∧
      x ≤ collisionCutoff m ∧
      (∀ i : PatternLabel m, patternDilation m (dilationCutoff m) i ≤ collisionCutoff m) ∧
      ∀ i : PatternLabel m, ∀ k < directionCutoff m,
        x + patternDilation m (dilationCutoff m) i * k + 1 ≤ collisionCutoff m := by
  let S := patternScale m
  let P := dilationCutoff m
  let F := momentOrder m
  let K := directionCutoff m
  let Q := patternModulus m P
  let Z := collisionCutoff m
  have hS : 64 ≤ S := by
    unfold S patternScale
    nth_rw 1 [← pow_one (64 : ℕ)]
    exact Nat.pow_le_pow_right (by decide) hm
  have hms : 18 * m ≤ S := eighteen_mul_le_scale hm
  have hSm : 36 ^ m ≤ S := Nat.pow_le_pow_left (by decide) _
  have hSn : 49 ^ m ≤ S := Nat.pow_le_pow_left (by decide) _
  have hSp : 16 * S + 4 ≤ P := linear_le_two_pow (by omega)
  have hF : F ≤ P := by
    change (64 ^ m) ^ 3 ≤ 2 ^ S
    rw [← pow_mul, show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hSF : S ≤ F := by
    change S ≤ S ^ 3
    nth_rw 1 [← pow_one S]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hK : K ≤ 2 ^ (2 * F) := by
    change 16 * F * 2 ^ F ≤ 2 ^ (2 * F)
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (by have := linear_le_two_pow (show 8 ≤ F by omega); omega)
  have hBound : 6 * m * 49 ^ m + 2 ≤ P := by
    have h1 : 6 * m * 49 ^ m + 2 ≤ S ^ 2 + 2 := by nlinarith
    apply h1.trans
    have h1' : S ^ 2 + 2 ≤ 2 ^ (12 * m + 1) := by
      have hS2 : S ^ 2 = 2 ^ (12 * m) := by
        change (64 ^ m) ^ 2 = _
        rw [← pow_mul, show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
        congr 1
        omega
      rw [show 2 ^ (12 * m + 1) = (2 : ℕ) ^ (12 * m) * 2 from pow_succ _ _, ← hS2]
      nlinarith
    exact h1'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ha (i : PatternLabel m) : patternDilation m P i ≤ 2 ^ (3 * P) := by
    rw [pow_mul]
    exact dilation_le_eight_pow (labelDigit_toNat_lt (patternScales_order hm).1 i)
  have hQ1 : Q ≤ 2 ^ (3 * P * S) := by
    calc
      _ ≤ ∏ _i : PatternLabel m, (2 : ℕ) ^ (3 * P) := prod_le_prod' fun i _ ↦ ha i
      _ = 2 ^ (3 * P * 36 ^ m) := by simp [card_patternLabel, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (3 * P) hSm)
  have hX : x ≤ 2 ^ ((3 * S + 4) * P) := by
    have hterm : primorial P * (6 * m * 49 ^ m) + 2 ≤ 2 ^ (4 * P) := by
      have h2 : primorial P * (6 * m * 49 ^ m) + 2 ≤ 4 ^ P * P + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul (primorial_le_four_pow _) (by omega)) _
      have h3 : 4 ^ P * P + 2 ≤ 4 ^ P * 4 ^ P := by
        have hp' : P < 2 ^ P := Nat.lt_two_pow_self
        have hp4 : 2 ^ P ≤ 4 ^ P := Nat.pow_le_pow_left (by decide) _
        have h4 : 1 < (4 : ℕ) ^ P := one_lt_pow₀ (by decide) (show P ≠ 0 by omega)
        nlinarith
      exact h2.trans (h3.trans (by rw [← pow_add, ← two_mul, pow_mul]; norm_num [pow_mul, mul_assoc]))
    have hx' := (Nat.le_of_lt hx).trans (Nat.mul_le_mul hQ1 hterm)
    rw [← pow_add] at hx'
    exact hx'.trans_eq (by congr 1; ring)
  have hX' : x ≤ 2 ^ (2 ^ (2 * S)) := by
    apply hX.trans
    apply Nat.pow_le_pow_right (by decide)
    have hP2 : P * P = 2 ^ (2 * S) := by change 2 ^ S * 2 ^ S = _; rw [← pow_add, two_mul]
    rw [← hP2]
    exact Nat.mul_le_mul_right _ (by omega)
  have hprod (i : PatternLabel m) : patternDilation m P i * K ≤ 2 ^ (2 ^ (2 * S)) := by
    have h := Nat.mul_le_mul (ha i) hK
    rw [← pow_add] at h
    apply h.trans (Nat.pow_le_pow_right (by decide) ?_)
    have hP2 : P * P = 2 ^ (2 * S) := by change 2 ^ S * 2 ^ S = _; rw [← pow_add, two_mul]
    rw [← hP2]
    nlinarith
  have hZ : 2 ^ (2 ^ (2 * S)) + 2 ^ (2 ^ (2 * S)) + 1 ≤ Z := by
    have h1 : 2 * S + 1 ≤ S ^ 2 := by nlinarith
    show _ ≤ 2 ^ (2 ^ S ^ 2)
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h1)
    have h3 : 2 ^ (2 * S) + 2 ≤ 2 ^ (2 * S + 1) := by
      rw [pow_succ]
      have : 1 < (2 : ℕ) ^ (2 * S) := one_lt_pow₀ (by decide) (show 2 * S ≠ 0 by omega)
      omega
    have h4 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h3
    rw [pow_add] at h4
    have hb : 1 ≤ (2 : ℕ) ^ (2 ^ (2 * S)) := Nat.one_le_pow _ _ (by decide)
    refine le_trans ?_ (h4.trans h2)
    norm_num
    omega
  have hQ' : Q ≤ 2 ^ (2 ^ (2 * S)) := hQ1.trans (by
    apply Nat.pow_le_pow_right (by decide)
    have hP2 : P * P = 2 ^ (2 * S) := by change 2 ^ S * 2 ^ S = _; rw [← pow_add, two_mul]
    rw [← hP2]
    nlinarith)
  have hK1 : 1 ≤ K := by
    have := (patternScales_order hm).2.2.2.2.2
    omega
  refine ⟨hQ'.trans (by omega), hX'.trans (by omega), ?_, ?_⟩
  · intro i
    exact (Nat.le_mul_of_pos_right _ hK1).trans ((hprod i).trans (by omega))
  · intro i k hk
    have hv : patternDilation m P i * k ≤ patternDilation m P i * K :=
      Nat.mul_le_mul_left _ hk.le
    have h := hv.trans (hprod i)
    change x + patternDilation m P i * k + 1 ≤ Z
    omega


theorem patternScale_le_momentOrder (m : ℕ) : patternScale m ≤ momentOrder m := by
  change patternScale m ≤ patternScale m ^ 3
  have h : 0 < patternScale m := by unfold patternScale; positivity
  nth_rw 1 [← pow_one (patternScale m)]
  exact Nat.pow_le_pow_right h (by decide)

theorem momentOrder_pos (m : ℕ) : 0 < momentOrder m := by
  unfold momentOrder patternScale
  positivity

theorem progressionLength_eq (m : ℕ) :
    progressionLength m = 2 ^ (4 * momentOrder m * 2 ^ momentOrder m) := by
  rw [progressionLength, primeCutoff, ← pow_mul]
  rw [Nat.mul_comm]

theorem directionCutoff_exp (m : ℕ) :
    (2 : ℕ) ^ directionCutoff m = (progressionLength m) ^ 4 := by
  rw [progressionLength_eq, ← pow_mul, directionCutoff]
  congr 1
  ring

theorem directionCutoff_add_two_le (m : ℕ) :
    directionCutoff m + 2 ≤ progressionLength m := by
  let E := 4 * momentOrder m * 2 ^ momentOrder m
  have hE : 8 ≤ E := by
    have hF := momentOrder_pos m
    have h : 1 < (2 : ℕ) ^ momentOrder m := one_lt_pow₀ (by decide) hF.ne'
    dsimp [E]
    nlinarith
  rw [progressionLength_eq]
  change directionCutoff m + 2 ≤ 2 ^ E
  have hD : directionCutoff m = 4 * E := by unfold directionCutoff E; ring
  rw [hD]
  exact (by omega : 4 * E + 2 ≤ 16 * E + 4).trans (linear_le_two_pow hE)

theorem dilationCutoff_sq_le_length (m : ℕ) :
    dilationCutoff m ^ 2 ≤ progressionLength m := by
  have hF : patternScale m ≤ momentOrder m := patternScale_le_momentOrder m
  have hpos := momentOrder_pos m
  rw [dilationCutoff, ← pow_mul, progressionLength_eq]
  apply Nat.pow_le_pow_right (by decide)
  have h : 1 ≤ 2 ^ momentOrder m := Nat.one_le_pow _ _ (by decide)
  nlinarith

theorem patternScale_le_cutoff (m : ℕ) : patternScale m ≤ dilationCutoff m :=
  Nat.lt_two_pow_self.le

theorem patternScale_le_length (m : ℕ) : patternScale m ≤ progressionLength m := by
  have h : 0 < dilationCutoff m := by unfold dilationCutoff; positivity
  apply (patternScale_le_cutoff m).trans
  exact (by nlinarith : dilationCutoff m ≤ dilationCutoff m ^ 2).trans (dilationCutoff_sq_le_length m)

theorem patternScale_le_primeCutoff (m : ℕ) : patternScale m ≤ primeCutoff m :=
  (patternScale_le_momentOrder m).trans
    (Nat.lt_two_pow_self.le.trans (by exact Nat.lt_two_pow_self.le))

theorem patternScale_le_collisionCutoff (m : ℕ) : patternScale m ≤ collisionCutoff m := by
  have h : 0 < patternScale m := by unfold patternScale; positivity
  have h' : patternScale m ≤ patternScale m ^ 2 := by nlinarith
  exact h'.trans (Nat.lt_two_pow_self.le.trans (by exact Nat.lt_two_pow_self.le))

theorem log_dilationCutoff (m : ℕ) :
    Real.log (dilationCutoff m : ℝ) = (patternScale m : ℝ) * Real.log 2 := by
  simp [dilationCutoff, Real.log_pow]

theorem log_primeCutoff (m : ℕ) :
    Real.log (primeCutoff m : ℝ) = (2 : ℝ) ^ momentOrder m * Real.log 2 := by
  simp [primeCutoff, Real.log_pow]

private theorem log_log_doubleExponent (n : ℕ) :
    Real.log (Real.log (((2 : ℕ) ^ (2 ^ n) : ℕ) : ℝ)) =
      (n : ℝ) * Real.log 2 + Real.log (Real.log 2) := by
  push_cast
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity), Real.log_pow]

theorem log_log_primeCutoff (m : ℕ) :
    Real.log (Real.log (primeCutoff m : ℝ)) =
      (momentOrder m : ℝ) * Real.log 2 + Real.log (Real.log 2) :=
  log_log_doubleExponent _

theorem log_log_collisionCutoff (m : ℕ) :
    Real.log (Real.log (collisionCutoff m : ℝ)) =
      (patternScale m : ℝ) ^ 2 * Real.log 2 + Real.log (Real.log 2) := by
  rw [collisionCutoff, log_log_doubleExponent, Nat.cast_pow]

theorem log_log_length_sub (m : ℕ) :
    Real.log (Real.log (progressionLength m : ℝ)) - Real.log (Real.log (primeCutoff m : ℝ)) =
      Real.log (4 : ℝ) + (18 : ℝ) * m * Real.log 2 := by
  have hF : 0 < (momentOrder m : ℝ) := by exact_mod_cast momentOrder_pos m
  have hp : 0 < Real.log (primeCutoff m : ℝ) := by rw [log_primeCutoff]; positivity
  rw [progressionLength, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by positivity) hp.ne', add_sub_cancel_right,
    Real.log_mul (by norm_num) hF.ne']
  simp [momentOrder, patternScale, Real.log_pow]
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
  push_cast
  ring

end ErdosSwarm.Erdos69
