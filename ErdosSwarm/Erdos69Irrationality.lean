import ErdosSwarm.Erdos69AffineAverage
import ErdosSwarm.Erdos69ScaleLimits
import ErdosSwarm.Erdos69Truncation

/-!
# Irrationality of the Erdős 69 binary series

Rationality forces the average phase on the constructed progression close to
one. The weighted residue model forces the same average close to zero.

The composite-dilation and six-term cancellation strategy follows the proof
outline in the [Open Proof Network annex](https://openproofnetwork.org/nodes/erdos-69/erdos-69/),
which credits the formalization in [plby/lean-proofs](https://github.com/plby/lean-proofs).
The estimates here use Chebyshev's bounds and Abel summation from Mathlib.
For the original irrationality result, see [Tao and Teräväinen](https://arxiv.org/abs/2512.01739).
-/

namespace ErdosSwarm.Erdos69

open Filter Finset
open scoped Topology ArithmeticFunction.omega

private theorem norm_patternAverage_sub_affine_le {m P x M q H B : ℕ}
    (hx : ∀ t i, patternResidue m P i < x + patternModulus m P * t)
    (hd : ∀ t i, patternDilation m P i ∣ x + patternModulus m P * t - patternResidue m P i)
    (hH : 6 * m + 1 ≤ H)
    (hB : ∀ t < M, ∀ i k, x + patternModulus m P * t + patternShift m P i k ≤ B * (k + 1))
    (hM : 0 < M) :
    ‖patternAverage m P x M q -
      (∑ t ∈ range M, binaryPhase (∑ i ∈ patternTerms m H,
        patternWeight m q i * (ω (x + patternShift m P i.1 i.2 + patternModulus m P * t) : ℝ))) /
        (M : ℂ)‖ ≤
      2 * Real.pi * q * 36 ^ m * B * (2 * (H + 2) / 2 ^ H) := by
  rw [patternAverage, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  apply (div_le_iff₀ hMR).mpr
  let E : ℝ := 2 * Real.pi * q * 36 ^ m * B * (2 * (H + 2) / 2 ^ H)
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ E) fun t ht ↦ ?_).trans ?_)
  · have h := norm_patternPhase_sub_truncation_le (q := q) (hx t) (hd t) hH (hB t (mem_range.mp ht))
    simpa only [add_right_comm x] using h
  · rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

private theorem norm_patternAverage_upper {m q x : ℕ} (hm : 0 < m)
    (hq : (q : ℝ) / 2 ^ (6 * m + 1) ≤ 1 / 2)
    (hx : x < patternModulus m (dilationCutoff m) *
      (primorial (dilationCutoff m) * (6 * m * 49 ^ m) + 2))
    (hxprog : ∀ t i, patternResidue m (dilationCutoff m) i <
      x + patternModulus m (dilationCutoff m) * t)
    (hd : ∀ t i, patternDilation m (dilationCutoff m) i ∣
      x + patternModulus m (dilationCutoff m) * t - patternResidue m (dilationCutoff m) i) :
    let L := 2 * Real.pi * q * (9 / 16 : ℝ) ^ m
    let A := ∑ p ∈ Nat.primesLE (primeCutoff m), (p : ℝ)⁻¹
    let B := ∑ p ∈ (Ioc (collisionCutoff m) (primeCutoff m)).filter Nat.Prime, (p : ℝ)⁻¹
    let C := ∑ p ∈ (Ioc (primeCutoff m) (progressionLength m)).filter Nat.Prime, (p : ℝ)⁻¹
    ‖patternAverage m (dilationCutoff m) x (progressionLength m) q‖ ≤
      Real.exp (-(4 * ((q : ℝ) / 2 ^ (6 * m + 1)) ^ 2 * B)) +
      2 * (Real.exp (2 * L * A) / (2 : ℝ) ^ momentOrder m) +
      (1 + (primeCutoff m : ℝ) * L) ^ momentOrder m * Real.exp 1 / progressionLength m +
      L * (C + 3) + 2 * L := by
  dsimp only
  let P := dilationCutoff m
  let Q := patternModulus m P
  let M := progressionLength m
  let Y := primeCutoff m
  let Z := collisionCutoff m
  let H := directionCutoff m
  let v (i : PatternLabel m × ℕ) := patternShift m P i.1 i.2
  let w := patternWeight m q
  let s := patternTerms m H
  let i₀ : PatternLabel m × ℕ := (zeroPatternLabel m, 6 * m + 1)
  let L := 2 * Real.pi * q * (9 / 16 : ℝ) ^ m
  obtain ⟨hP', hP, hZ, hZY, hYM, hH⟩ := patternScales_order hm
  have hZM := hZY.trans hYM
  have hM : 0 < M := Nat.zero_lt_of_lt (hZ.trans_le hZM)
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hQ, hxZ, ha, hv⟩ := patternScales_size hm hx
  have hQ0 : 0 < Q := patternScale_modulus_pos m
  have hx0 : 0 < x := by simpa using (Nat.zero_le _).trans_lt (hxprog 0 (zeroPatternLabel m))
  have hxb (t : ℕ) (ht : t < M) : x + Q * t ≤ M ^ 2 := by
    have h := Nat.add_le_add (hxZ.trans hZM) (Nat.mul_le_mul_right t (hQ.trans hZM))
    rw [Nat.add_comm (M : ℕ), ← Nat.mul_succ] at h
    exact h.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht))
  have hcap : ∀ i ∈ s, ∀ t < M, x + v i + Q * t ≤ M ^ 2 := by
    intro i hi t ht
    have hk : i.2 < H := (mem_Ico.mp (mem_product.mp hi).2).2
    have hv0 : v i ≤ patternDilation m P i.1 * i.2 := Nat.sub_le _ _
    have hb : x + patternDilation m P i.1 * i.2 + 1 ≤ Z := hv i.1 _ hk
    have hi' : x + v i ≤ M :=
      (Nat.add_le_add_left hv0 x).trans ((Nat.le_succ _).trans (hb.trans hZM))
    have h := Nat.add_le_add hi' (Nat.mul_le_mul_right t (hQ.trans hZM))
    rw [Nat.add_comm (M : ℕ), ← Nat.mul_succ] at h
    exact h.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht))
  have hv' : ∀ i ∈ s, v i + 1 ≤ Z := by
    intro i hi
    have h : x + patternDilation m P i.1 * i.2 + 1 ≤ Z :=
      hv i.1 i.2 (mem_Ico.mp (mem_product.mp hi).2).2
    have hv0 : v i ≤ patternDilation m P i.1 * i.2 := Nat.sub_le _ _
    omega
  have hi₀ : i₀ ∈ s := by
    change 6 * m + 1 < H at hH
    simp [i₀, s, patternTerms, hH]
  have hmin (i : PatternLabel m × ℕ) (hi : i ∈ s) (hne : i ≠ i₀) : v i₀ < v i := by
    have hj := (mem_Ico.mp (mem_product.mp hi).2).1
    change 6 * m + 1 ≤ i.2 at hj
    change patternShift m P (zeroPatternLabel m) (6 * m + 1) < patternShift m P i.1 i.2
    apply patternShift_min (Nat.lt_succ_self _) hj
    by_contra! hn
    exact hne (Prod.ext hn.1 (Nat.le_antisymm hn.2 hj))
  have hw : w i₀ = (q : ℝ) / 2 ^ (6 * m + 1) := by simp [i₀, w, patternWeight]
  have hmphase := norm_affine_primeFactor_average_le (Y := Y) (r := momentOrder m) s v w hx0 hM hcap hQ0 hQ hZ.le hv'
    i₀ hi₀ hmin (by rw [hw]; positivity) (by rwa [hw]) (sum_abs_patternWeight_le m H q)
  have hB : ∀ t < M, ∀ i k, x + Q * t + patternShift m P i k ≤ M ^ 2 * (k + 1) := by
    intro t ht i k
    have ha' : patternDilation m P i ≤ M ^ 2 :=
      (ha i).trans (hZM.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hM))
    have hv0 : patternShift m P i k ≤ patternDilation m P i * k := Nat.sub_le _ _
    have h := Nat.add_le_add (hxb t ht) (hv0.trans (Nat.mul_le_mul_right k ha'))
    nlinarith only [h]
  have htrunc := norm_patternAverage_sub_affine_le (q := q) hxprog hd hH.le hB hM
  have herr : 2 * Real.pi * (q : ℝ) * 36 ^ m * ((M ^ 2 : ℕ) : ℝ) * (2 * (H + 2) / 2 ^ H) ≤ 2 * L := by
    have hH2 : (H : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast directionCutoff_add_two_le m
    have hmS : (patternScale m : ℝ) ≤ M := by exact_mod_cast patternScale_le_length m
    have hcast : (2 : ℝ) ^ H = (M : ℝ) ^ 4 := by exact_mod_cast directionCutoff_exp m
    have hl : L = 2 * Real.pi * q * (36 : ℝ) ^ m / (patternScale m : ℝ) := by
      change 2 * Real.pi * q * (9 / 16 : ℝ) ^ m = 2 * Real.pi * q * 36 ^ m / (patternScale m : ℝ)
      rw [show (9 / 16 : ℝ) = 36 / 64 by norm_num, div_pow]
      simp [patternScale, mul_div_assoc]
    rw [Nat.cast_pow, hcast, hl]
    have hS0 : 0 < (patternScale m : ℝ) := by unfold patternScale; positivity
    calc
      _ ≤ 2 * Real.pi * q * (36 : ℝ) ^ m * (M : ℝ) ^ 2 *
          (2 * (M : ℝ) / (M : ℝ) ^ 4) := by
        gcongr
      _ = 2 * (2 * Real.pi * q * (36 : ℝ) ^ m) / (M : ℝ) := by
        field_simp
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hS0 hmS)
          (by norm_num)
  have htriangle := norm_le_norm_add_norm_sub
    ((∑ t ∈ range M, binaryPhase (∑ i ∈ s, w i * (ω (x + v i + Q * t) : ℝ))) / (M : ℂ))
    (patternAverage m P x M q)
  dsimp only at hmphase
  rw [hw] at hmphase
  rw [norm_sub_rev] at htriangle
  simpa only [L, mul_assoc] using htriangle.trans (add_le_add hmphase (htrunc.trans herr))

private theorem patternCorrectionBound_le {m q : ℕ} (hm : 0 < m) :
    patternCorrectionBound m (dilationCutoff m) (progressionLength m) q ≤
      12 * (2 * Real.pi * q * (9 / 16 : ℝ) ^ m) := by
  let S := patternScale m
  let P := dilationCutoff m
  let M := progressionLength m
  have hS : 0 < (S : ℝ) := by unfold S patternScale; positivity
  have hP : 0 < (P : ℝ) := by unfold P dilationCutoff; positivity
  have hM : 0 < (M : ℝ) := by
    have := (patternScales_order hm).2.2.1.trans_le
      ((patternScales_order hm).2.2.2.1.trans (patternScales_order hm).2.2.2.2.1)
    exact_mod_cast Nat.zero_lt_of_lt this
  have h1 : (P : ℝ) / M ≤ 1 / S := by
    have hPS : (S : ℝ) ≤ P := by exact_mod_cast patternScale_le_cutoff m
    have hPM : (P : ℝ) ^ 2 ≤ M := by exact_mod_cast dilationCutoff_sq_le_length m
    rw [div_le_div_iff₀ hM hS, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hPS hP.le]
  have h2 : Real.log 8 / Real.log (P : ℝ) = 3 / S := by
    rw [log_dilationCutoff, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    have hl : 0 < Real.log (2 : ℝ) := by positivity
    change 3 * Real.log 2 / ((S : ℝ) * Real.log 2) = 3 / (S : ℝ)
    field_simp
  rw [patternCorrectionBound, h2]
  have hW : (9 / 16 : ℝ) ^ m = (36 : ℝ) ^ m / (S : ℝ) := by
    rw [show (9 / 16 : ℝ) = 36 / 64 by norm_num, div_pow]
    simp [S, patternScale]
  rw [hW]
  change 4 * Real.pi * q * 36 ^ m * (3 / (S : ℝ) + 3 * (P : ℝ) / (M : ℝ)) ≤ _
  rw [mul_div_assoc]
  calc
    _ ≤ 4 * Real.pi * q * (36 : ℝ) ^ m * (3 / (S : ℝ) + 3 * (1 / (S : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) _) (by positivity)
    _ = _ := by ring

private theorem exp_moment_bound {a L A : ℝ} {F : ℕ}
    (hL : 0 ≤ L) (hA : A ≤ a * (F : ℝ)) (hLa : L * a ≤ Real.log 2 / 4) :
    Real.exp (2 * L * A) / (2 : ℝ) ^ F ≤ Real.exp (-(Real.log 2 / 2) * F) := by
  have hpow : (2 : ℝ) ^ F = Real.exp ((F : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hpow, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hA hL,
    mul_le_mul_of_nonneg_right hLa (Nat.cast_nonneg F)]

private theorem crt_scale_bound {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    (1 + (primeCutoff m : ℝ) * L) ^ momentOrder m * Real.exp 1 / progressionLength m ≤
      Real.exp 1 / (patternScale m : ℝ) := by
  let Y := (primeCutoff m : ℝ)
  let S := (patternScale m : ℝ)
  let F := momentOrder m
  have hY : 2 ≤ Y := by
    have h := (patternScales_order hm).2.2.1.trans_le (patternScales_order hm).2.2.2.1
    change (2 : ℝ) ≤ primeCutoff m
    exact_mod_cast (show 2 ≤ primeCutoff m from h)
  have hS : 0 < S := by unfold S patternScale; positivity
  have hSY : S ≤ Y := by
    change (patternScale m : ℝ) ≤ primeCutoff m
    exact_mod_cast patternScale_le_primeCutoff m
  have hF : 0 < F := momentOrder_pos m
  have hb : 1 + Y * L ≤ Y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hL1 (by linarith : 0 ≤ Y)]
  have hpow : (1 + Y * L) ^ F ≤ Y ^ (2 * F) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hb _
  have hprod : (1 + Y * L) ^ F * S ≤ Y ^ (4 * F) := calc
    _ ≤ Y ^ (2 * F) * Y := mul_le_mul hpow hSY hS.le (by positivity)
    _ = Y ^ (2 * F + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  rw [progressionLength, Nat.cast_pow, div_le_div_iff₀ (by positivity) hS]
  nlinarith only [mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg 1)]

private theorem model_scale_bound {b B : ℝ} {m q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hB : b * (momentOrder m : ℝ) ≤ B) :
    Real.exp (-(4 * ((q : ℝ) / 2 ^ (6 * m + 1)) ^ 2 * B)) ≤
      Real.exp (-(b * (patternScale m : ℝ))) := by
  apply Real.exp_le_exp.mpr
  have hS : (0 : ℝ) < patternScale m := by unfold patternScale; positivity
  have he : (2 : ℝ) ^ (6 * m + 1) = 2 * (patternScale m : ℝ) := by
    rw [pow_succ, pow_mul, patternScale, Nat.cast_pow]
    norm_num [mul_comm]
  have hF : 4 * ((q : ℝ) / 2 ^ (6 * m + 1)) ^ 2 * (momentOrder m : ℝ) =
      (q : ℝ) ^ 2 * (patternScale m : ℝ) := by
    rw [he, momentOrder, Nat.cast_pow]
    field_simp
    norm_num
  have hm := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ 4 * ((q : ℝ) / 2 ^ (6 * m + 1)) ^ 2 by positivity)
  have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (q : ℝ) ^ 2 by nlinarith)
    (show 0 ≤ b * (patternScale m : ℝ) by positivity)
  have heq : 4 * ((q : ℝ) / 2 ^ (6 * m + 1)) ^ 2 * (b * (momentOrder m : ℝ)) =
      b * ((q : ℝ) ^ 2 * (patternScale m : ℝ)) := by
    rw [← hF]
    ring
  rw [heq] at hm
  nlinarith only [hm, hh]

/-- The irrationality assertion in Formal Conjectures. -/
theorem omega_series_irrational : type_of% @Erdos69.erdos_69 := by
  apply irrational_omega_series_of_patternAverage
  intro q hq
  obtain ⟨a, b, c, ha, hb, hc, hmass⟩ := reciprocalMass_scales
  let L (m : ℕ) := 2 * Real.pi * q * (9 / 16 : ℝ) ^ m
  have hL := patternWeight_rate q
  have hmL : ∀ᶠ m : ℕ in atTop, L m < min 1 (Real.log 2 / (4 * a)) :=
    hL.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
  have hqsmall : ∀ᶠ m : ℕ in atTop, (q : ℝ) / 2 ^ (6 * m + 1) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop q] with m hm
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ]
    have h := (Nat.lt_two_pow_self (n := 6 * m)).le
    have h' : (q : ℝ) ≤ 2 ^ (6 * m) := by exact_mod_cast hm.trans (by omega : m ≤ 6 * m) |>.trans h
    linarith
  let g (m : ℕ) :=
    Real.exp (-(b * (patternScale m : ℝ))) + 2 * Real.exp (-(Real.log 2 / 2) * momentOrder m) +
      Real.exp 1 / (patternScale m : ℝ) + c * (L m * ((m : ℝ) + 1)) + 14 * L m
  have hg : Tendsto g atTop (𝓝 0) := by
    have h₁ : Tendsto (fun m : ℕ ↦ Real.exp (-(b * (patternScale m : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (patternScale_tendsto.const_mul_atTop hb))
    have hl : 0 < Real.log (2 : ℝ) / 2 := by positivity
    have h₂ : Tendsto (fun m : ℕ ↦ Real.exp (-(Real.log 2 / 2) * momentOrder m)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (momentOrder_tendsto.const_mul_atTop hl))
      simpa only [Function.comp_def, neg_mul] using h
    have h₃ : Tendsto (fun m : ℕ ↦ Real.exp 1 / (patternScale m : ℝ)) atTop (𝓝 0) :=
      patternScale_tendsto.const_div_atTop _
    have h₄ := (patternWeight_linear_rate q).const_mul c
    simpa [g, L] using (((h₁.add (h₂.const_mul 2)).add h₃).add h₄).add (hL.const_mul 14)
  have hevent : ∀ᶠ m : ℕ in atTop, g m < 1 :=
    hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hall := (eventually_ge_atTop (1 : ℕ)).and (hmL.and (hqsmall.and (hmass.and hevent)))
  obtain ⟨m, hm, hLm, hqm, hmassm, hgm⟩ := hall.exists
  obtain ⟨hP', hP, hZ, hZY, hYM, _⟩ := patternScales_order hm
  obtain ⟨x, hx, hprog⟩ := exists_pattern_progression hP'
  have hxprog (t i) := (hprog t i).1
  have hd (t i) := (hprog t i).2
  refine ⟨m, dilationCutoff m, x, progressionLength m, hP, hP',
    Nat.zero_lt_of_lt (hZ.trans_le (hZY.trans hYM)), ?_, ?_, ?_⟩
  · simpa using hxprog 0
  · simpa using hd 0
  · have hbound := norm_patternAverage_upper hm hqm hx hxprog hd
    have hL0 : 0 ≤ L m := by unfold L; positivity
    have hLa : L m * a ≤ Real.log 2 / 4 := by
      have h := (lt_min_iff.mp hLm).2.le
      have h' := (le_div_iff₀ (show 0 < 4 * a by positivity)).mp h
      linarith
    have hmodel := model_scale_bound hb hq hmassm.2.1
    have he := exp_moment_bound hL0 hmassm.1 hLa
    have hcrt := crt_scale_bound hm hL0 (lt_min_iff.mp hLm).1.le
    have hlarge := mul_le_mul_of_nonneg_left hmassm.2.2 hL0
    have hcor := patternCorrectionBound_le (q := q) hm
    dsimp [g] at hgm
    dsimp only at hbound
    change patternCorrectionBound m (dilationCutoff m) (progressionLength m) q ≤ 12 * L m at hcor
    nlinarith only [hbound, hmodel, he, hcrt, hlarge, hcor, hgm]

end ErdosSwarm.Erdos69
