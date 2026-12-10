import ErdosSwarm.Erdos530Gap94.LargeEvent
import ErdosSwarm.Erdos530Gap94.RadiusLoss

/-!
# Finite width of a retained terminal leaf for the 47/50 bound in Erdős #530

This file proves W4–W6 of `PLAN.md`, following the finite-width argument of
`experiments/erdos530/upper-slope/NOTES.md` §§4–5. Suppose the width bound fails on
a retained leaf. Take a maximum independent set `S` and `⌈b m⌉` outsiders, where
`b = (1 - α/m + η)/δ`. Choose the radius `R = n/320` closest to `1/b` (W4).
Divide the excess of the lower bound `ScaledLower` over `R` by `vR`, where
`v = R b`. The quotient is at least
`(β - ρ²) b - 2(1 - α/m) = 2η`, by the radius loss (10). The upper bound
`PackedUpper` and the incidence error of W5 give the same score less than
`R + 2η(1 - ρ)R`. Since `v ≥ 1 - ρ`, the two bounds contradict each other.
`FiniteWidth` itself is defined in `LargeEvent.lean`, which uses it for T4.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (leaves)
open ErdosSwarm.Erdos530Gap78 (exists_indep_card_eq)

noncomputable section

/-- W4. The closest multiple of 1/80 to 1/b, including b = 1 and ties. -/
theorem nearest_radius {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ n : ℕ, 320 ≤ n ∧ 4 ∣ n ∧ |(n : ℝ) / 320 - 1 / b| ≤ rho := by
  let k := ⌊80 / b + 1 / 2⌋₊
  have hu : (80 : ℝ) ≤ 80 / b := (le_div_iff₀ hb).mpr (by linarith)
  have hlo : (k : ℝ) ≤ 80 / b + 1 / 2 := Nat.floor_le (by positivity)
  have hhi : 80 / b + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 80 ≤ k := Nat.le_floor (by push_cast; linarith)
  refine ⟨4 * k, by omega, dvd_mul_right _ _, ?_⟩
  rw [abs_le]
  push_cast
  unfold rho
  rw [show 80 / b = 80 * (1 / b) by ring] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

/-- W5. Equation (11) has enough slack at both endpoints of this radius interval. -/
theorem error_row {M : ℕ} (hm : LargeHost M) {R : ℝ} (hR : R ∈ Set.Icc 1 maxRadius) :
    incidenceError (w M) R < 2 * eta * (1 - rho) * R := by
  let t : ℝ := 2 ^ 14
  have ht : 0 < t := by norm_num [t]
  have hw : t ≤ w M := (scale_facts hm).1
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR.1
  have peak : W 0 = 9410 / 93 := by norm_num [W, ErdosSwarm.Erdos530Gap96.tent]
  let A := 1536 / t ^ 4
  let B := 8 * (1 / t ^ 14 + 3600 / t ^ 10 + 8 / t ^ 2)
  let C := 7680 / t ^ 7 + 6656 / t ^ 10 + 2 / t ^ 16
  have hABC : (9410 / 93 : ℝ) * (A + B + maxRadius * C) < 2 * eta * (1 - rho) := by
    norm_num [A, B, C, t, maxRadius, delta, eta, rho]
  have hA : A ≤ R * A := le_mul_of_one_le_left (by dsimp [A]; positivity) hR.1
  have hC : R * C ≤ maxRadius * C := mul_le_mul_of_nonneg_right hR.2 (by dsimp [C]; positivity)
  calc incidenceError (w M) R ≤ incidenceError t R := by
         unfold incidenceError
         rw [peak]
         gcongr
       _ = (9410 / 93) * (A + R * B + R * (R * C)) := by
         dsimp [incidenceError, A, B, C]; rw [peak]; ring
       _ ≤ (9410 / 93) * (R * A + R * B + R * (maxRadius * C)) :=
         mul_le_mul_of_nonneg_left
           (add_le_add (add_le_add hA le_rfl) (mul_le_mul_of_nonneg_left hC hR₀.le)) (by norm_num)
       _ = (9410 / 93) * (A + B + maxRadius * C) * R := by ring
       _ < _ := mul_lt_mul_of_pos_right hABC hR₀

/-- The score excess identity behind W6. With `v = R b`, `δ b = 1 - x + η` and
`β = ρ² + 2δ`, the excess of the scaled lower bound over `R + 2ηvR` is exactly
`R (ρ² b v - (v - 1)²)`, which the radius loss (10) makes nonnegative. -/
theorem width_excess (R b x : ℝ) (hb : b * (delta : ℝ) = 1 - x + eta) :
    2 * (R * b) * R * x - (R * b) ^ 2 * (R - beta) - R - 2 * eta * (R * b) * R =
      R * (rho ^ 2 * b * (R * b) - (R * b - 1) ^ 2) := by
  have hβ : beta = rho ^ 2 + 2 * (delta : ℝ) := by norm_num [beta, rho, delta]
  rw [hβ]
  linear_combination (2 * R ^ 2 * b) * hb

/-- W6. If the width fails, select ceil(bm) outsiders for
b = (1 - α/m + η)/δ. The two bounds on the same weighted score contradict W5. -/
theorem width_of_bounds (_hc : Census) (_ha : AlphaUpper) (_hu : PackedUpper)
    (_hl : ScaledLower) (_he : type_of% @error_row) : FiniteWidth := by
  intro M hm C hC hcard P hP hret
  by_contra hfail
  push Not at hfail
  obtain ⟨hcut, -⟩ := scale_facts hm
  obtain ⟨hL12, -, hL16⟩ := lastLevel_bounds hm
  obtain ⟨hsub, -⟩ := _hc hC hcard hL12 hL16 P hP
  have hα := _ha hm hC hcard P hP
  -- Parameters of the failing leaf.
  have hm0 : 0 < m M := lt_of_lt_of_le (by positivity) hm
  have hM0 : 0 < M := Nat.cast_pos.mp (Real.sqrt_pos.mp hm0)
  have hδ : (delta : ℝ) = 31099 / 256000 := rfl
  have hδ0 : (0 : ℝ) < delta := by rw [hδ]; norm_num
  have hw2 : (2 : ℝ) ^ 28 ≤ w M ^ 2 := by
    calc (2 : ℝ) ^ 28 = (2 ^ 14) ^ 2 := by norm_num
      _ ≤ w M ^ 2 := pow_le_pow_left₀ (by norm_num) hcut 2
  have hf : recFrac M ≤ 1 / 1600 := by
    rw [recFrac, div_le_iff₀ (by positivity)]
    linarith only [hw2]
  set a : ℝ := (alpha P : ℝ) with ha_def
  set x := a / m M with hx_def
  have hax : a = x * m M := by rw [hx_def]; field_simp
  set lam := 1 - x + eta with hlam_def
  set b := lam / (delta : ℝ) with hb_def
  have hbδ : b * (delta : ℝ) = lam := div_mul_cancel₀ _ hδ0.ne'
  have hx_hi : x ≤ 1 + eta / 2 := by
    rw [hx_def, div_le_iff₀ hm0]; exact hα
  have hx_lo : kappa - recFrac M ≤ x := by
    rw [hx_def, le_div_iff₀ hm0]; exact hret
  have hlam_lo : eta / 2 ≤ lam := by rw [hlam_def]; linarith only [hx_hi]
  have hlam_hi : lam ≤ (delta : ℝ) := by
    rw [hlam_def]
    have hκ : kappa = 1 - (delta : ℝ) + 1 / 400 := by rw [kappa, q]
    rw [hκ] at hx_lo
    unfold eta
    linarith only [hx_lo, hf]
  have hη : (0 : ℝ) < eta := by norm_num [eta]
  have hlam0 : 0 < lam := lt_of_lt_of_le (by linarith only [hη]) hlam_lo
  have hb0 : 0 < b := div_pos hlam0 hδ0
  have hb1 : b ≤ 1 := (div_le_one hδ0).mpr hlam_hi
  -- W4: the radius closest to 1/b.
  obtain ⟨n, hn320, hn4, hnr⟩ := nearest_radius hb0 hb1
  set R : ℝ := (n : ℝ) / 320 with hR_def
  have hR1 : 1 ≤ R := by
    rw [hR_def, le_div_iff₀ (by norm_num)]
    exact_mod_cast (show 1 * 320 ≤ n by omega)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  rw [abs_le] at hnr
  have hinvb : 1 / b ≤ 2 * (delta : ℝ) / eta := by
    rw [hb_def, one_div_div, div_le_div_iff₀ hlam0 hη]
    nlinarith only [hlam_lo, hδ0]
  have hRmax : R ≤ maxRadius := by
    rw [maxRadius]; linarith only [hnr.2, hinvb]
  have hRmem : R ∈ Set.Icc 1 maxRadius := ⟨hR1, hRmax⟩
  have hv_lo : 1 - rho ≤ R * b := by
    have h1 : (1 / b - rho) * b ≤ R * b :=
      mul_le_mul_of_nonneg_right (by linarith only [hnr.1]) hb0.le
    rw [sub_mul, one_div_mul_cancel hb0.ne'] at h1
    have hρ : (0 : ℝ) ≤ rho := by norm_num [rho]
    nlinarith only [h1, hb1, hρ]
  have hv_hi : R * b ≤ 1 + rho := by
    have h1 : R * b ≤ (1 / b + rho) * b :=
      mul_le_mul_of_nonneg_right (by linarith only [hnr.2]) hb0.le
    rw [add_mul, one_div_mul_cancel hb0.ne'] at h1
    have hρ : (0 : ℝ) ≤ rho := by norm_num [rho]
    nlinarith only [h1, hb1, hρ]
  -- A maximum independent set and ⌈b m⌉ outsiders.
  obtain ⟨S, hSU, hSind, hScard⟩ := exists_indep_card_eq P.graph P.live
  have hSa : (S.card : ℝ) = a := by rw [ha_def, hScard]; rfl
  have hUS : ((P.live \ S).card : ℝ) = P.live.card - a := by
    rw [← hSa, eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_eq_card hSU
  have hgap : b * m M ≤ ((P.live \ S).card : ℝ) := by
    rw [hUS]
    have hlm : (1 + eta) * m M - a = lam * m M := by rw [hlam_def, hax]; ring
    have h1 : lam * m M ≤ (delta : ℝ) * (P.live.card - a) := by linarith only [hfail, hlm]
    rw [← hbδ] at h1
    have h2 : (delta : ℝ) * (b * m M) ≤ (delta : ℝ) * (P.live.card - a) := by linarith only [h1]
    exact le_of_mul_le_mul_left h2 hδ0
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hgap)
  have hbB : b * m M ≤ B.card := by rw [hBcard]; exact Nat.le_ceil _
  have hBlt : (B.card : ℝ) < b * m M + 1 := by
    rw [hBcard]; exact Nat.ceil_lt_add_one (by positivity)
  have hmax400 : maxRadius ≤ 400 := by norm_num [maxRadius, delta, eta, rho]
  have hm_big : (1000 : ℝ) ≤ m M := le_trans (by norm_num) hm
  have hBR : (B.card : ℝ) ≤ 2 * m M / R := by
    rw [le_div_iff₀ hR0]
    have h1 : (B.card : ℝ) * R ≤ (b * m M + 1) * R :=
      mul_le_mul_of_nonneg_right hBlt.le hR0.le
    have h2 : (b * m M + 1) * R = (R * b) * m M + R := by ring
    have h3 : (R * b) * m M ≤ (1 + rho) * m M := mul_le_mul_of_nonneg_right hv_hi hm0.le
    have hρ : rho = 1 / 160 := rfl
    rw [hρ] at h3
    linarith only [h1, h2, h3, hRmax, hmax400, hm_big]
  have hS2 : (S.card : ℝ) ≤ 2 * m M := by
    rw [hSa]
    have : (1 + eta / 2) * m M ≤ 2 * m M :=
      mul_le_mul_of_nonneg_right (by norm_num [eta]) hm0.le
    linarith only [hα, this]
  have hShost : S ⊆ host M :=
    hSU.trans (subset_union_right.trans (hsub.trans hC))
  have hBhost : B ⊆ host M :=
    (hBsub.trans sdiff_subset).trans (subset_union_right.trans (hsub.trans hC))
  -- The two bounds on the same score.
  obtain ⟨g, hup⟩ := _hu hm hC hcard P hP S hSU hSind hS2 B hBsub R hRmem hBR
  have hlow : 2 * (R * b) * (R / m M) * S.card - (R * b) ^ 2 * (R - beta) ≤
      totalScore M R S B g := _hl hM0 hn320 hn4 hb0 hShost hBhost hbB g
  have herr := _he hm hRmem
  have hloss : (R * b - 1) ^ 2 ≤ rho ^ 2 * b * (R * b) := by
    have h := radius_rounding_loss_le hb0 hR1 (abs_le.mpr hnr)
    rwa [div_le_iff₀ (mul_pos hR0 hb0)] at h
  have hexc := width_excess R b x hbδ
  have hscale : 2 * (R * b) * (R / m M) * S.card = 2 * (R * b) * R * x := by
    rw [hSa, hax]; field_simp
  rw [hscale] at hlow
  have hR_nonneg : 0 ≤ R * (rho ^ 2 * b * (R * b) - (R * b - 1) ^ 2) :=
    mul_nonneg hR0.le (by linarith only [hloss])
  have hvR : 2 * eta * (1 - rho) * R ≤ 2 * eta * (R * b) * R := by
    have := mul_le_mul_of_nonneg_left hv_lo (by positivity : (0 : ℝ) ≤ 2 * eta * R)
    linarith only [this]
  linarith only [hlow, hup, herr, hexc, hR_nonneg, hvR]

end

end ErdosSwarm.Erdos530Gap94
