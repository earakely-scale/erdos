import ErdosSwarm.Erdos28AbelPrefix

/-!
# Abel-weighted prefixes at low first-moment cutoffs in Erdős problem 28

Along cutoffs with first moment at most `2X + K√X`, the prefix below
`⌊X/2⌋` has Abel mass asymptotic to `√(2L)` whenever `√X/L → 0` and
`L/X → 0`. Each fixed nontrivial unit phase has mass `o(√L)`.
The phase `-1` splits the Abel mass equally between the even and odd terms.

The proof uses the finite prefix-square estimate from task `t-352eb6a1d5`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

/-- The positive radius for Abel weights on scale `L`. -/
noncomputable def abelRadius (L : ℝ) : ℝ := Real.exp (-L⁻¹)

private theorem radius_pos (L : ℝ) : 0 < abelRadius L := Real.exp_pos _

private theorem radius_lt_one {L : ℝ} (hL : 0 < L) : abelRadius L < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hL))

private theorem tendsto_inv_scale {X : ℕ → ℕ} {L : ℕ → ℝ}
    (hX : Tendsto X atTop atTop) (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0)) :
    Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun j => (inv_pos.mpr (hL j)).le) _ hsmall
  filter_upwards [hX.eventually_ge_atTop 1] with j hj
  rw [← one_div]
  exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (by exact_mod_cast hj)) (hL j).le

-- With u = ⌊X/2⌋ / L, we have X/L ≤ 3u eventually. This absorbs both
-- the moving cutoff and the extra factor X/L in the finite error estimate.
private theorem tendsto_abel_tails {X : ℕ → ℕ} {L : ℕ → ℝ}
    (hX : Tendsto X atTop atTop) (hL : ∀ j, 0 < L j)
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => abelRadius (L j) ^ (X j / 2)) atTop (𝓝 0) ∧
      Tendsto (fun j => (X j : ℝ) / L j * abelRadius (L j) ^ (X j / 2)) atTop (𝓝 0) := by
  let u (j : ℕ) : ℝ := ((X j / 2 : ℕ) : ℝ) / L j
  have hpos : ∀ᶠ j in atTop, 0 < L j / (X j : ℝ) := by
    filter_upwards [hX.eventually_gt_atTop 0] with j hj
    exact div_pos (hL j) (Nat.cast_pos.mpr hj)
  have hratio : Tendsto (fun j => (X j : ℝ) / L j) atTop atTop := by
    apply (tendsto_nhdsWithin_iff.mpr ⟨hlarge, hpos⟩).inv_tendsto_nhdsGT_zero.congr
    intro j
    exact inv_div _ _
  have hthree : ∀ᶠ j in atTop, (X j : ℝ) / L j ≤ 3 * u j := by
    filter_upwards [hX.eventually_ge_atTop 2] with j hj
    dsimp [u]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show X j ≤ 3 * (X j / 2) by omega))
      (hL j).le
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hratio.atTop_div_const (by norm_num : (0 : ℝ) < 3))
    exact hthree.mono fun j hj => (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
  have hpow (j : ℕ) : abelRadius (L j) ^ (X j / 2) = Real.exp (-u j) := by
    rw [abelRadius, ← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    ring
  simp_rw [hpow]
  refine ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp hu, ?_⟩
  have hdecay : Tendsto (fun j => 3 * (u j * Real.exp (-u j))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (div_nonneg
    (Nat.cast_nonneg _) (hL j).le) (Real.exp_pos _).le) ?_ hdecay
  filter_upwards [hthree] with j hj
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le

private theorem tendsto_radius {L : ℕ → ℝ}
    (hinv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun j => abelRadius (L j)) atTop (𝓝 1) := by
  simpa [abelRadius] using hinv.neg.rexp

-- The inequalities exp(-t) ≤ (1-exp(-t))/t ≤ 1 avoid differentiating
-- the geometric-series denominator at t = 0.
private theorem tendsto_radius_denominator {L : ℕ → ℝ} (hL : ∀ j, 0 < L j)
    (hinv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun j => (1 - abelRadius (L j)) * L j) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_radius hinv) tendsto_const_nhds
  · intro j
    have hr := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (L j)⁻¹) (radius_pos (L j)).le
    rw [abelRadius, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hr
    apply (div_le_iff₀ (hL j)).mp
    change abelRadius (L j) / L j ≤ 1 - abelRadius (L j)
    simp only [div_eq_mul_inv, abelRadius]
    nlinarith only [hr]
  · intro j
    apply (le_div_iff₀ (hL j)).mp
    rw [one_div, abelRadius]
    linarith only [Real.add_one_le_exp (-(L j)⁻¹)]

private theorem tendsto_radial_geom {N : ℕ → ℕ} {L : ℕ → ℝ} (hL : ∀ j, 0 < L j)
    (hinv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0))
    (htail : Tendsto (fun j => abelRadius (L j) ^ N j) atTop (𝓝 0)) :
    Tendsto (fun j => (∑ s ∈ range (N j), (abelRadius (L j) : ℂ) ^ s) / (L j : ℂ))
      atTop (𝓝 1) := by
  have hnum : Tendsto (fun j => 1 - abelRadius (L j) ^ N j) atTop (𝓝 1) := by
    simpa only [sub_zero] using htail.const_sub 1
  have h := hnum.div (tendsto_radius_denominator hL hinv) one_ne_zero
  have hreal : Tendsto (fun j => (∑ s ∈ range (N j), abelRadius (L j) ^ s) / L j)
      atTop (𝓝 1) := by
    rw [div_one] at h
    apply h.congr
    intro j
    dsimp only [Pi.div_apply]
    rw [← div_div, geom_sum_eq (radius_lt_one (hL j)).ne]
    congr 1
    simpa only [neg_sub] using
      (neg_div_neg_eq (abelRadius (L j) ^ N j - 1) (abelRadius (L j) - 1))
  simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one]
    using hreal.ofReal

private theorem tendsto_phase_geom {N : ℕ → ℕ} {L : ℕ → ℝ} (hL : ∀ j, 0 < L j)
    (hinv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0))
    (htail : Tendsto (fun j => abelRadius (L j) ^ N j) atTop (𝓝 0))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    Tendsto (fun j => (∑ s ∈ range (N j), (ζ * (abelRadius (L j) : ℂ)) ^ s) / (L j : ℂ))
      atTop (𝓝 0) := by
  let z (j : ℕ) : ℂ := ζ * (abelRadius (L j) : ℂ)
  have hnorm (j : ℕ) : ‖z j‖ = abelRadius (L j) := by
    simp only [z, norm_mul, hζ, one_mul, Complex.norm_of_nonneg (radius_pos _).le]
  have hpow : Tendsto (fun j => z j ^ N j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_pow, hnorm] using htail
  have hz : Tendsto z atTop (𝓝 ζ) := by
    simpa [z] using (tendsto_radius hinv).ofReal.const_mul ζ
  have hgeom := (hpow.sub_const 1).div (hz.sub_const 1) (sub_ne_zero.mpr hne)
  have h := hgeom.mul hinv.ofReal
  simp only [Complex.ofReal_zero, mul_zero] at h
  apply h.congr
  intro j
  have hne' : z j ≠ 1 := fun heq => (radius_lt_one (hL j)).ne (by rw [← hnorm, heq, norm_one])
  change _ = (∑ s ∈ range (N j), z j ^ s) / (L j : ℂ)
  rw [geom_sum_eq hne', Complex.ofReal_inv, div_eq_mul_inv _ (L j : ℂ)]
  rfl

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)
local notation "G(" N "," z ")" => (∑ s ∈ range N, (z : ℂ) ^ s)

private theorem prefix_error_le_of_low (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X : ℕ} (hX : 1 ≤ X) {K : ℝ} (hK : 0 ≤ K)
    (hlow : (M(A,X) : ℝ) ≤ 2 * X + K * Real.sqrt X) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖basisPrefixSum A (X / 2) z ^ 2 - 2 * G(X / 2,z)‖ ≤
      (K + 2 * Real.sqrt (2 + K)) * Real.sqrt X + 4 * ((A + A)ᶜ.ncard : ℝ) +
        (2 + K) * X * ‖z‖ ^ (X / 2) := by
  have hroot : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hX))
  have hsize : (M(A,X) : ℝ) ≤ (2 + K) * X := by
    linarith only [hlow, mul_le_mul_of_nonneg_left hroot hK]
  have hsqrt := Real.sqrt_le_sqrt hsize
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 + K)] at hsqrt
  have htail := mul_le_mul_of_nonneg_right hsize (pow_nonneg (norm_nonneg z) (X / 2))
  apply (norm_basisPrefixSum_sq_sub_geom_le_of_cofinite A hA (X / 2) X (by omega) z hz).trans
  linarith only [hlow, hsqrt, htail]

private theorem tendsto_prefix_error (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, (M(A,X j) : ℝ) ≤ 2 * X j + K * Real.sqrt (X j))
    (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0))
    (hinv : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0))
    (htail : Tendsto (fun j => (X j : ℝ) / L j * abelRadius (L j) ^ (X j / 2)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = abelRadius (L j)) :
    Tendsto (fun j => (basisPrefixSum A (X j / 2) (z j) ^ 2 - 2 * G(X j / 2,z j)) /
      (L j : ℂ)) atTop (𝓝 0) := by
  let C := K + 2 * Real.sqrt (2 + K)
  let H : ℝ := (A + A)ᶜ.ncard
  have hbound : Tendsto (fun j => C * (Real.sqrt (X j) / L j) + 4 * H * (L j)⁻¹ +
      (2 + K) * ((X j : ℝ) / L j * abelRadius (L j) ^ (X j / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hsmall.const_mul C).add (hinv.const_mul (4 * H))).add (htail.const_mul (2 + K))
  apply squeeze_zero_norm' _ hbound
  filter_upwards [hlow, hX.eventually_ge_atTop 1] with j hj hjX
  have hfinite := prefix_error_le_of_low A hA hjX hK hj (z j) ((hz j).le.trans
    (radius_lt_one (hL j)).le)
  rw [hz j] at hfinite
  rw [norm_div, Complex.norm_of_nonneg (hL j).le]
  apply (div_le_div_of_nonneg_right hfinite (hL j).le).trans_eq
  dsimp [C, H]
  ring

private theorem tendsto_norm_of_sq {f : ℕ → ℂ} {q : ℂ}
    (h : Tendsto (fun j => f j ^ 2) atTop (𝓝 q)) :
    Tendsto (fun j => ‖f j‖) atTop (𝓝 (Real.sqrt ‖q‖)) := by
  simpa only [norm_pow, Real.sqrt_sq (norm_nonneg _)] using h.norm.sqrt

private theorem basisPrefixSum_ofReal (A : Set ℕ) (N : ℕ) (r : ℝ) :
    basisPrefixSum A N (r : ℂ) = ((∑ a ∈ (range N).filter (· ∈ A), r ^ a : ℝ) : ℂ) := by
  simp only [basisPrefixSum, Complex.ofReal_sum, Complex.ofReal_pow]

/-- At every intermediate scale the positive Abel sum has normalized limit `√2`.
At each fixed unit phase other than one the normalized sum tends to zero. -/
theorem tendsto_abel_basisPrefixSum (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, (M(A,X j) : ℝ) ≤ 2 * X j + K * Real.sqrt (X j))
    (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => basisPrefixSum A (X j / 2) (abelRadius (L j)) / (Real.sqrt (L j) : ℂ))
      atTop (𝓝 (Real.sqrt 2 : ℂ)) ∧
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ≠ 1 →
      Tendsto (fun j => basisPrefixSum A (X j / 2) (ζ * (abelRadius (L j) : ℂ)) /
        (Real.sqrt (L j) : ℂ)) atTop (𝓝 0) := by
  have hinv := tendsto_inv_scale hX hL hsmall
  obtain ⟨htail, hweighted⟩ := tendsto_abel_tails hX hL hlarge
  have hsquare (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = abelRadius (L j)) (g : ℂ)
      (hg : Tendsto (fun j => G(X j / 2,z j) / (L j : ℂ)) atTop (𝓝 g)) :
      Tendsto (fun j => (basisPrefixSum A (X j / 2) (z j) / (Real.sqrt (L j) : ℂ)) ^ 2)
        atTop (𝓝 (2 * g)) := by
    have herr := tendsto_prefix_error A hA hK hX hlow hL hsmall hinv hweighted z hz
    have h := herr.add (hg.const_mul 2)
    rw [zero_add] at h
    apply h.congr
    intro j
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (hL j).le]
    ring
  constructor
  · have hs := hsquare (fun j => (abelRadius (L j) : ℂ))
      (fun j => Complex.norm_of_nonneg (radius_pos _).le) 1 (tendsto_radial_geom hL hinv htail)
    rw [mul_one] at hs
    have hn := (tendsto_norm_of_sq hs).ofReal
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    apply hn.congr
    intro j
    rw [basisPrefixSum_ofReal, ← Complex.ofReal_div, Complex.norm_of_nonneg]
    exact div_nonneg (sum_nonneg fun a _ => pow_nonneg (radius_pos _).le a) (Real.sqrt_nonneg _)
  · intro ζ hζ hne
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hs := hsquare (fun j => ζ * (abelRadius (L j) : ℂ))
      (fun j => by simp only [norm_mul, hζ, one_mul, Complex.norm_of_nonneg (radius_pos _).le])
      0 (tendsto_phase_geom hL hinv htail hζ hne)
    simpa only [mul_zero, norm_zero, Real.sqrt_zero] using tendsto_norm_of_sq hs

private theorem parity_split (S : Finset ℕ) (r : ℝ) :
    (∑ a ∈ S, r ^ a) + (∑ a ∈ S, (-r) ^ a) = 2 * ∑ a ∈ S.filter Even, r ^ a ∧
    (∑ a ∈ S, r ^ a) - (∑ a ∈ S, (-r) ^ a) = 2 * ∑ a ∈ S.filter Odd, r ^ a := by
  constructor
  · rw [← sum_add_distrib, sum_filter, mul_sum]
    apply sum_congr rfl
    intro a _
    rcases Nat.even_or_odd a with he | ho
    · rw [he.neg_pow, if_pos he, two_mul]
    · rw [ho.neg_pow, if_neg (Nat.not_even_iff_odd.mpr ho)]
      ring
  · rw [← sum_sub_distrib, sum_filter, mul_sum]
    apply sum_congr rfl
    intro a _
    rcases Nat.even_or_odd a with he | ho
    · rw [he.neg_pow, if_neg (Nat.not_odd_iff_even.mpr he)]
      ring
    · rw [ho.neg_pow, if_pos ho]
      ring

/-- The even and odd elements each contribute asymptotic Abel mass `√L / √2`
along the same low first-moment cutoffs and intermediate scales. -/
theorem tendsto_abel_even_odd (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, (M(A,X j) : ℝ) ≤ 2 * X j + K * Real.sqrt (X j))
    (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ Even a),
      abelRadius (L j) ^ a) / Real.sqrt (L j)) atTop (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ Odd a),
      abelRadius (L j) ^ a) / Real.sqrt (L j)) atTop (𝓝 (1 / Real.sqrt 2)) := by
  obtain ⟨hradial, hphase⟩ := tendsto_abel_basisPrefixSum A hA hK hX hlow hL hsmall hlarge
  let S (j : ℕ) := (range (X j / 2)).filter (· ∈ A)
  let r (j : ℕ) := abelRadius (L j)
  have hp : Tendsto (fun j => (∑ a ∈ S j, r j ^ a) / Real.sqrt (L j)) atTop (𝓝 (Real.sqrt 2)) := by
    apply tendsto_ofReal_iff.mp
    simpa only [S, r, basisPrefixSum_ofReal, Complex.ofReal_div] using hradial
  have hm : Tendsto (fun j => (∑ a ∈ S j, (-r j) ^ a) / Real.sqrt (L j)) atTop (𝓝 0) := by
    apply tendsto_ofReal_iff.mp
    simpa only [S, r, neg_one_mul, ← Complex.ofReal_neg, basisPrefixSum_ofReal,
      Complex.ofReal_div, Complex.ofReal_zero] using hphase (-1) (by simp) (by norm_num)
  have hc : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    apply (div_eq_div_iff (by norm_num) (by positivity)).mpr
    rw [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_mul]
  constructor
  · have h := (hp.add hm).div_const 2
    rw [add_zero, hc] at h
    apply h.congr
    intro j
    rw [← add_div, (parity_split (S j) (r j)).1]
    simp only [S, r, filter_filter]
    ring
  · have h := (hp.sub hm).div_const 2
    rw [sub_zero, hc] at h
    apply h.congr
    intro j
    rw [← sub_div, (parity_split (S j) (r j)).2]
    simp only [S, r, filter_filter]
    ring

end ErdosSwarm.Erdos28
