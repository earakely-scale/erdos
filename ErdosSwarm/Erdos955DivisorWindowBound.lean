import ErdosSwarm.Erdos955DivisorWindow
import ErdosSwarm.Erdos955DivisorTupleBound
import ErdosSwarm.Erdos955DivisorWindowExceptions

/-!
# The one-sided divisor window and the Pollack–Pomerance–Thompson bound

We count inputs with a divisor in `(X^(1/2-θ), √X]` using the finite estimates
for good and exceptional inputs. For fixed `0 < θ ≤ 1/8`, the normalized bound
has a limit in `X`. The prime cutoffs `X^γ` and `X^θ` and the small-prime part
cutoff `X^ν` give a limit at most `41 * θ^(1/37875)` when
`γ = θ^(1/1000)` and `ν = θ^(99/100)`.

This supplies the window estimate used for the target-growth variant of Erdős
problem 955. See also `experiments/erdos955/divisor-window/NOTES.md` for the
elementary divisor-window argument and its relation to *Divisor-sum fibers*.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open scoped Classical Topology

-- At y = X^θ the log-log difference is log(1/θ), independent of X.
private noncomputable def windowCap (θ : ℝ) : ℕ :=
  ⌊(17 / 12 : ℝ) * (-Real.log θ)⌋₊

/-- Sum of the five exceptional-input estimates and the tuple estimate, divided by X. -/
private noncomputable def windowMajorant (θ γ ν : ℝ) (X : ℕ) : ℝ :=
  let u := (Real.log X)⁻¹
  (X : ℝ) ^ (-(3 / 8 : ℝ)) + 32 * γ + 4 * (θ / ν) + (⌊(X : ℝ) ^ θ⌋₊ : ℝ)⁻¹ +
    Real.exp ((7 / 500) * u + Real.log θ / 37875) +
    ((7 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ windowCap θ / γ ^ 2) * (u + (θ + ν)) * (u + 1)

private theorem eventually_card_window_le {θ γ ν : ℝ} (hθ : 0 < θ) (hθ₈ : θ ≤ 1 / 8)
    (hθγ : θ ≤ γ) (hγ₁ : γ ≤ 1) (hν : 0 < ν) :
    ∀ᶠ X : ℕ in atTop,
      ((divisorWindowInputs X ⌊(X : ℝ) ^ ((1 / 2 : ℝ) - θ)⌋₊ X.sqrt).card : ℝ) ≤
        windowMajorant θ γ ν X * X := by
  obtain ⟨z₀, _, hgood⟩ := exists_goodDivisorWindowInputs_bound
  obtain ⟨y₀, _, hbad⟩ := exists_card_divisorWindowInputs_sdiff_good_le
  have hyTop : Tendsto (fun X : ℕ => (X : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hyTop.eventually_ge_atTop (max y₀ z₀), eventually_gt_atTop (1 : ℕ)]
    with X hcut hX
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hγ := hθ.trans_le hθγ
  let A := (X : ℝ) ^ ((1 / 2 : ℝ) - θ)
  let B := (X : ℝ) ^ (1 / 2 : ℝ)
  let y := (X : ℝ) ^ θ
  let z := (X : ℝ) ^ γ
  let S := (X : ℝ) ^ ν
  let M := (X : ℝ) ^ (1 / 8 : ℝ)
  have hA : 0 < A := Real.rpow_pos_of_pos hx₀ _
  have hB : 0 < B := Real.rpow_pos_of_pos hx₀ _
  have hS : 1 < S := Real.one_lt_rpow hx hν
  have hM : 1 < M := Real.one_lt_rpow hx (by norm_num)
  have hyz : y ≤ z := Real.rpow_le_rpow_of_exponent_le hx.le hθγ
  have hzX : z ≤ X := Real.rpow_le_self_of_one_le hx.le hγ₁
  have hMA : M ≤ A := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hD : Real.log (Real.log X) - Real.log (Real.log y) = -Real.log θ := by
    rw [Real.log_rpow hx₀, Real.log_mul hθ.ne' hL.ne']
    ring
  have hwidth : Real.log (B * S / A) = (θ + ν) * Real.log X := by
    rw [Real.log_div (mul_pos hB (zero_lt_one.trans hS)).ne' hA.ne',
      Real.log_mul hB.ne' (zero_lt_one.trans hS).ne']
    simp only [A, B, S, Real.log_rpow hx₀]
    ring
  have hexc := hbad X y z S M A B ((le_max_left ..).trans hcut) hyz hzX hS hM hMA hAB
  dsimp only at hexc
  rw [hD] at hexc
  have htuple := hgood X ⌊y⌋₊ ⌊M⌋₊ (windowCap θ) A B S z (by omega) hA hAB hS.le
    (((le_max_right ..).trans hcut).trans hyz) (Nat.floor_mono hyz) (Nat.floor_mono hMA)
  have hcard := (Nat.cast_le (α := ℝ)).mpr (card_le_card_sdiff_add_card
    (s := divisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊)
    (t := goodDivisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ ⌊y⌋₊ ⌊z⌋₊ ⌊S⌋₊ ⌊M⌋₊ (windowCap θ)))
  rw [Nat.cast_add] at hcard
  have hsmall : M * B = (X : ℝ) ^ (-(3 / 8 : ℝ)) * X := by
    rw [← Real.rpow_add hx₀, show (1 / 8 + 1 / 2 : ℝ) = -(3 / 8) + 1 by norm_num,
      Real.rpow_add hx₀, Real.rpow_one]
  have hzPart : 4 * (X : ℝ) * Real.log z / Real.log M = 32 * γ * X := by
    simp only [z, M, Real.log_rpow hx₀]
    field_simp [hL.ne']
    ring
  have hyPart : 4 * (X : ℝ) * Real.log y / Real.log S = 4 * (θ / ν) * X := by
    simp only [y, S, Real.log_rpow hx₀]
    field_simp [hL.ne', hν.ne']
  have htupleEq : (7 / 5 : ℝ) ^ 2 * X * (2 : ℝ) ^ windowCap θ *
      (1 + Real.log (B * S / A)) * (1 + Real.log X) / (Real.log z) ^ 2 =
      ((7 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ windowCap θ / γ ^ 2) *
        ((Real.log X)⁻¹ + (θ + ν)) * ((Real.log X)⁻¹ + 1) * X := by
    rw [hwidth, Real.log_rpow hx₀]
    field_simp [hL.ne', hγ.ne']
  have hBfloor : ⌊B⌋₊ = X.sqrt := by
    rw [show B = Real.sqrt X from (Real.sqrt_eq_rpow _).symm, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rw [← hBfloor]
  apply hcard.trans ((add_le_add hexc htuple).trans_eq ?_)
  rw [hsmall, hzPart, hyPart, htupleEq]
  dsimp only [windowMajorant, y]
  rw [show (7 / 500 : ℝ) / Real.log X - -Real.log θ / 37875 =
    (7 / 500) * (Real.log X)⁻¹ + Real.log θ / 37875 by ring]
  ring

private theorem tendsto_windowMajorant {θ : ℝ} (hθ : 0 < θ) (γ ν : ℝ) :
    Tendsto (windowMajorant θ γ ν) atTop
      (𝓝 (32 * γ + 4 * (θ / ν) + θ ^ (1 / 37875 : ℝ) +
        ((7 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ windowCap θ / γ ^ 2) * (θ + ν))) := by
  have hsmall : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 8 : ℝ))).comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun X : ℕ => (⌊(X : ℝ) ^ θ⌋₊ : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop))).inv_tendsto_atTop
  have hu : Tendsto (fun X : ℕ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hmoment := ((hu.const_mul (7 / 500)).add_const (Real.log θ / 37875)).rexp
  have htuple := (((hu.add_const (θ + ν)).const_mul
    ((7 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ windowCap θ / γ ^ 2)).mul (hu.add_const 1))
  rw [Real.rpow_def_of_pos hθ, mul_one_div]
  unfold windowMajorant
  simpa only [mul_zero, zero_add, add_zero, mul_one] using
    (((((hsmall.add_const (32 * γ)).add_const (4 * (θ / ν))).add hfloor).add hmoment).add htuple)

/-- The floor in the prime-count cap costs at most the power θ^(-(17/12) log 2). -/
private theorem two_pow_windowCap_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (2 : ℝ) ^ windowCap θ ≤ θ ^ (-(17 / 12 * Real.log 2)) := by
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (2 : ℝ) ^ ((17 / 12 : ℝ) * (-Real.log θ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Nat.floor_le (mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hθ.le hθ₁))))
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hθ]
      congr 1
      ring

private theorem tuple_limit_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    let γ := θ ^ (1 / 1000 : ℝ)
    let ν := θ ^ (99 / 100 : ℝ)
    (2 : ℝ) ^ windowCap θ * (θ + ν) / γ ^ 2 ≤ 2 * θ ^ (1 / 250 : ℝ) := by
  intro γ ν
  let κ := (17 / 12 : ℝ) * Real.log 2
  have hθν : θ ≤ ν := Real.self_le_rpow_of_le_one hθ.le hθ₁ (by norm_num)
  calc
    _ ≤ θ ^ (-κ) * (2 * ν) / γ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg γ)
      exact mul_le_mul (two_pow_windowCap_le hθ hθ₁) (by linarith) (by positivity)
        (Real.rpow_nonneg hθ.le _)
    _ = 2 * θ ^ (-κ + 99 / 100 - 2 / 1000) := by
      have hγsq : γ ^ 2 = θ ^ (2 / 1000 : ℝ) := by
        rw [show (2 / 1000 : ℝ) = 1 / 1000 * (2 : ℕ) by norm_num, Real.rpow_mul_natCast hθ.le]
      rw [hγsq, Real.rpow_sub hθ, Real.rpow_add hθ]
      dsimp only [ν]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hθ hθ₁ ?_) (by norm_num)
      dsimp only [κ]
      linarith only [Real.log_two_lt_d9]

/-- For fixed width all four terms in the limit are bounded by powers of θ. -/
private theorem window_limit_le {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    let γ := θ ^ (1 / 1000 : ℝ)
    let ν := θ ^ (99 / 100 : ℝ)
    32 * γ + 4 * (θ / ν) + θ ^ (1 / 37875 : ℝ) +
      ((7 / 5 : ℝ) ^ 2 * (2 : ℝ) ^ windowCap θ / γ ^ 2) * (θ + ν) ≤
      41 * θ ^ (1 / 37875 : ℝ) := by
  intro γ ν
  have hratio : θ / ν = θ ^ (1 / 100 : ℝ) := by
    rw [show (1 / 100 : ℝ) = 1 - 99 / 100 by norm_num, Real.rpow_sub hθ, Real.rpow_one]
  have hpower {a : ℝ} (ha : 1 / 37875 ≤ a) : θ ^ a ≤ θ ^ (1 / 37875 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hθ hθ₁ ha
  have htuple := mul_le_mul_of_nonneg_left (tuple_limit_le hθ hθ₁)
    (by norm_num : 0 ≤ (7 / 5 : ℝ) ^ 2)
  change (7 / 5 : ℝ) ^ 2 * (2 ^ windowCap θ * (θ + ν) / γ ^ 2) ≤ _ at htuple
  rw [hratio, show ((7 / 5 : ℝ) ^ 2 * 2 ^ windowCap θ / γ ^ 2) * (θ + ν) =
    (7 / 5 : ℝ) ^ 2 * (2 ^ windowCap θ * (θ + ν) / γ ^ 2) by ring]
  have hγ : γ ≤ θ ^ (1 / 37875 : ℝ) := hpower (by norm_num)
  linarith only [htuple, hγ, hpower (a := 1 / 100) (by norm_num),
    hpower (a := 1 / 250) (by norm_num), Real.rpow_nonneg hθ.le (1 / 37875)]

/-- For every tolerance there is a fixed positive width below the square root
whose divisor window meets at most the prescribed fraction of inputs for all large X. -/
theorem divisorWindowHypothesis : DivisorWindowHypothesis := by
  intro η hη
  let θ := min (1 / 8 : ℝ) ((η / 82) ^ (37875 : ℕ))
  have hθ : 0 < θ := lt_min (by norm_num) (pow_pos (by positivity) _)
  have hθ₈ : θ ≤ 1 / 8 := min_le_left ..
  have hθ₁ : θ ≤ 1 := hθ₈.trans (by norm_num)
  have hηbound : θ ^ (1 / 37875 : ℝ) ≤ η / 82 := calc
    _ ≤ ((η / 82) ^ (37875 : ℕ)) ^ (1 / 37875 : ℝ) :=
      Real.rpow_le_rpow hθ.le (min_le_right ..) (by norm_num)
    _ = η / 82 := by
      simpa only [Nat.cast_ofNat, one_div] using
        Real.pow_rpow_inv_natCast (x := η / 82) (by positivity) (n := 37875) (by decide)
  let γ := θ ^ (1 / 1000 : ℝ)
  let ν := θ ^ (99 / 100 : ℝ)
  have hfinite := eventually_card_window_le hθ hθ₈
    (show θ ≤ γ from Real.self_le_rpow_of_le_one hθ.le hθ₁ (by norm_num))
    (Real.rpow_le_one hθ.le hθ₁ (by norm_num))
    (show 0 < ν from Real.rpow_pos_of_pos hθ _)
  have hlimit := (tendsto_windowMajorant hθ γ ν).eventually_lt_const
    ((window_limit_le hθ hθ₁).trans_lt (by linarith only [hηbound, hη] :
      41 * θ ^ (1 / 37875 : ℝ) < η))
  refine ⟨θ, hθ, hθ₈.trans_lt (by norm_num), ?_⟩
  filter_upwards [hfinite, hlimit] with X hX hlim
  have hset : ((Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧
      ⌊(X : ℝ) ^ ((1 / 2 : ℝ) - θ)⌋₊ < d ∧ d ≤ X.sqrt) =
        divisorWindowInputs X ⌊(X : ℝ) ^ ((1 / 2 : ℝ) - θ)⌋₊ X.sqrt := by
    ext n
    simp only [mem_filter, mem_divisorWindowInputs, mem_Ioc]
  rw [hset]
  exact hX.trans (mul_le_mul_of_nonneg_right hlim.le (Nat.cast_nonneg X))

/-- The aliquot preimage of any target of growth at most X^(1/2+o(1)) has density zero. -/
theorem pollack_pomerance_thompson_bound :
    type_of% @_root_.Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound :=
  pollack_pomerance_thompson_bound_of_divisorWindow divisorWindowHypothesis

end ErdosSwarm.Erdos955
