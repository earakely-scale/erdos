import ErdosSwarm.Erdos530Gap.WindowMissing
import ErdosSwarm.Erdos530Gap78.SignedCount
import Batteries.Tactic.OpenPrivate

/-!
# The window identity with multiplicities (Erdős #530, brief B3d)

`experiments/erdos530/upper-deletion-constant/NOTES.md` §4, "Passing the uniform window
certificate to `Q₀`". The accepted chain `Erdos530Gap/WindowEnergy.lean`,
`WindowRamps.lean`, `WindowMissing.lean` is stated for Sidon seeds: there the increasing
pairs of the seed are in bijection with the represented positive differences. For an
arbitrary finite `S ⊆ [1, M]` each positive difference `d` is counted with its multiplicity
`r_S(d) = |differenceStarts S d|`:

* `integral_count_sq`: `∫ count² = |S| h + 2h ∑_{d} r_S(d) (1 − d/(Mh))₊` (the window
  identity);
* `energy_add_signed_le`: `∫ count² + 2h · signedTent ≤ |S| h + M h²`, where
  `signedTent = ∑_d (1 − r_S(d)) (1 − d/(Mh))₊` replaces the missing tents;
* `signedTent_le`, `signedMissing_le`: the one-width and five-width estimates of
  `missingTent_le` and `missing_le`, with the same right sides, for the signed count
  `signedMissing` (`Q₀`) of `SignedCount.lean`.

No hypothesis on `S` beyond `S ⊆ host M` is used. The private lemmas of the accepted files
are used through `open private`; the accepted files are not changed.
-/

namespace ErdosSwarm.Erdos530Gap78.WindowSigned

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.WindowAnalysis

open private integral_box_mul integrable_box_mul count_sq grid_tent_le from
  ErdosSwarm.Erdos530Gap.WindowEnergy

open private continuous_profile profile_atom profile_sq_integral from
  ErdosSwarm.Erdos530Gap.WindowRamps

open private weighted weighted_add weighted_mul weighted_sum weighted_mono weighted_tent
  weighted_ramp singleRamp_scale from ErdosSwarm.Erdos530Gap.WindowMissing

noncomputable section

/-- The tents of all positive differences, each with the signed multiplicity
`1 − r_S(d)`. For a Sidon set this is `missingTent`. -/
def signedTent (M : ℕ) (S : Finset ℕ) (h : ℝ) : ℝ :=
  ∑ d ∈ host M, (1 - ((differenceStarts S d).card : ℝ)) * tent (M * h) d

/-- The increasing pairs of `S`, sorted by their difference. -/
theorem triangular_sum {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) (g : ℕ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, if a < b then g (b - a) else 0) =
      ∑ d ∈ host M, ((differenceStarts S d).card : ℝ) * g d := by
  have rhs (d : ℕ) : ((differenceStarts S d).card : ℝ) * g d =
      ∑ a ∈ S, if a + d ∈ S then g d else 0 := by
    rw [differenceStarts, ← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [rhs]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' (fun b => b - a) (fun d => a + d)
  · intro b hb
    obtain ⟨hb, hab⟩ := mem_filter.mp hb
    have hM := (mem_Icc.mp (hS hb)).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [Nat.add_sub_of_le hab.le]⟩
  · intro d hd
    obtain ⟨hd, had⟩ := mem_filter.mp hd
    have h1 := (mem_Icc.mp hd).1
    exact mem_filter.mpr ⟨had, by omega⟩
  · intro b hb
    have := (mem_filter.mp hb).2
    omega
  · intro d _
    omega
  · intro b _
    rfl

/-- The window identity: the exact second moment of the window count of any finite set. -/
theorem integral_count_sq {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    {h : ℝ} (hh : 0 < h) :
    (∫ t, count M S h t ^ 2) = S.card * h +
      2 * h * (∑ d ∈ host M, ((differenceStarts S d).card : ℝ) * tent (M * h) d) := by
  let U (a b : ℕ) : ℝ := if a < b then tent (M * h) (b - a) else 0
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have ordered {a b : ℕ} (hab : a ≤ b) :
      (∫ t, box h (Row.position M a) t * box h (Row.position M b) t) =
        h * tent (M * h) (b - a) := by
    have mono : Row.position M a ≤ Row.position M b :=
      div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab) _) hm.le
    rw [integral_box_mul mono, tent, mul_max_of_nonneg _ _ hh.le, mul_zero, Nat.cast_sub hab]
    unfold Row.position
    congr 1
    field_simp
    ring
  have splitPair (a b : ℕ) :
      (∫ t, box h (Row.position M a) t * box h (Row.position M b) t) =
        (if a = b then h else 0) + h * U a b + h * U b a := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [ordered hab.le, U, hab, hab.ne, not_lt.mpr hab.le]
    · simp [ordered (le_refl a), U, tent]
    · simp_rw [mul_comm (box h (Row.position M a) _)]
      simp [ordered hba.le, U, hba, hba.ne', not_lt.mpr hba.le]
  have diag (a : ℕ) (ha : a ∈ S) : (∑ b ∈ S, if a = b then h else 0) = h := by simp [ha]
  simp only [count_sq]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => integrable_box_mul _ _ _)]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_box_mul _ _ _), splitPair,
    sum_add_distrib, ← mul_sum]
  rw [sum_congr rfl diag, sum_comm (f := fun a b => U b a)]
  simp only [sum_const, nsmul_eq_mul]
  rw [show (∑ a ∈ S, ∑ b ∈ S, U a b) = _ from triangular_sum hS (tent (M * h))]
  ring

/-- Subtracting the weighted multiplicities from the full positive grid gives an energy
budget for the signed tents. -/
theorem energy_add_signed_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    {h : ℝ} (hh : 0 < h) :
    (∫ t, count M S h t ^ 2) + 2 * h * signedTent M S h ≤ S.card * h + M * h ^ 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hg := mul_le_mul_of_nonneg_left (grid_tent_le M (mul_pos hm hh)) hh.le
  have hp : signedTent M S h = (∑ d ∈ host M, tent (M * h) d) -
      ∑ d ∈ host M, ((differenceStarts S d).card : ℝ) * tent (M * h) d := by
    rw [signedTent, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [integral_count_sq hM hS hh, hp]
  linarith only [hg]

/-- The one-width estimate of `missingTent_le` for the signed tents of any finite set. -/
theorem signedTent_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (a : ℝ) :
    signedTent M S h ≤ S.card / 2 + (M - (S.card : ℝ) ^ 2) * h / 2 +
      (S.card : ℝ) ^ 2 * h ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3) +
      S.card * a *
        ∑ i ∈ S, (singleRamp h (Row.position M i) + singleRamp h (1 - Row.position M i)) := by
  -- the test profile of `WindowRamps.lean` enters through its three properties only
  suffices key : ∀ B : ℝ → ℝ, Continuous B →
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        (∫ t in (y - h)..y, B t) = h - a * (singleRamp h y + singleRamp h (1 - y))) →
      (∫ t in - h..1, B t ^ 2) = 1 + h * (1 - 2 * a + 2 * a ^ 2 / 3) →
      signedTent M S h ≤ S.card / 2 + (M - (S.card : ℝ) ^ 2) * h / 2 +
        (S.card : ℝ) ^ 2 * h ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3) +
        S.card * a *
          ∑ i ∈ S, (singleRamp h (Row.position M i) + singleRamp h (1 - Row.position M i)) from
    key _ (continuous_profile h a) (fun _ hy => profile_atom hh a hy)
      (profile_sq_integral hh hh' a)
  intro B hBc hBatom hBsq
  let k : ℝ := S.card
  let C := count M S h
  let R := ∑ i ∈ S, (singleRamp h (Row.position M i) + singleRamp h (1 - Row.position M i))
  have mix : (∫ t in - h..1, C t * B t) = k * h - a * R := by
    rw [count_mul_integral hS hh (hBc.intervalIntegrable _ _)]
    rw [sum_congr rfl (fun i hi => hBatom _ (position_mem (hS hi))), sum_sub_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]
  have hCB : IntervalIntegrable (fun t => C t * B t) volume (-h) 1 := by
    change IntervalIntegrable (fun t => count M S h t * B t) volume (-h) 1
    apply IntervalIntegrable.mul_continuousOn (integrable_count M S h).intervalIntegrable
    exact hBc.continuousOn
  have test := intervalIntegral.integral_nonneg_of_forall (μ := volume) (a := -h) (b := 1)
    (by linarith) (fun t => sq_nonneg (C t - k * h * B t))
  have poly (t : ℝ) : (C t - k * h * B t) ^ 2 =
      C t ^ 2 - (2 * k * h) * (C t * B t) + (k * h) ^ 2 * B t ^ 2 := by ring
  simp_rw [poly] at test
  rw [intervalIntegral.integral_add
        (((integrable_count_sq M S h).intervalIntegrable).sub (hCB.const_mul _))
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (integrable_count_sq M S h).intervalIntegrable
        (hCB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mix,
      count_sq_interval hS, hBsq] at test
  have energy := energy_add_signed_le hM hS hh
  change signedTent M S h ≤ k / 2 + (M - k ^ 2) * h / 2 +
    k ^ 2 * h ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3) + k * a * R
  apply le_of_mul_le_mul_left (a := 2 * h) _ (by positivity)
  change (∫ t, count M S h t ^ 2) + _ ≤ k * h + _ at energy
  linarith only [test, energy]

/-- The five-width estimate of `missing_le` for the signed count `Q₀ = signedMissing` of
any finite `S ⊆ [1, M]`: the right side is the one of the Sidon case. -/
theorem signedMissing_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) :
    signedMissing M τ S ≤ (S.card : ℝ) / 2 * (70623 / 625) +
      (M - (S.card : ℝ) ^ 2) * τ / 2 * (18785187 / 20000) +
      (S.card : ℝ) ^ 2 * τ ^ 2 * (-48340875795333 / 16000000000) +
      S.card * τ * ∑ i ∈ S, boundary τ (Row.position M i) := by
  let k : ℝ := S.card
  let R (i : ℕ) (l a : ℝ) := a * singleRamp l (Row.position M i / τ) +
    a * singleRamp l ((1 - Row.position M i) / τ)
  have per (l a : ℝ) (hl : 0 < l) (hl' : l ≤ 50) :
      signedTent M S (τ * l) ≤ k / 2 * 1 + (M - k ^ 2) * τ / 2 * l +
        k ^ 2 * τ ^ 2 * (l ^ 2 / 2 * (1 - 2 * a + 2 * a ^ 2 / 3)) +
        k * τ * (∑ i ∈ S, R i l a) := by
    have H := signedTent_le hM hS (mul_pos hτ hl)
      (by nlinarith [mul_le_mul_of_nonneg_left hl' hτ.le]) a
    have he : k * a * (∑ i ∈ S, (singleRamp (τ * l) (Row.position M i) +
        singleRamp (τ * l) (1 - Row.position M i))) = k * τ * (∑ i ∈ S, R i l a) := by
      simp only [mul_sum, singleRamp_scale hτ, R]
      apply sum_congr rfl
      intros; ring
    change signedTent M S (τ * l) ≤ k / 2 + (_ - k ^ 2) * _ / 2 + k ^ 2 * _ / 2 * _ +
      k * a * _ at H
    rw [he] at H
    linarith only [H]
  have lhs : weighted (fun l _ => signedTent M S (τ * l)) = signedMissing M τ S := by
    unfold signedTent signedMissing
    rw [weighted_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [weighted_mul, weighted_tent, mul_comm]
  have H := weighted_mono per
  rw [lhs] at H
  simp only [weighted_add, weighted_mul, weighted_sum] at H
  have hR (i : ℕ) : weighted (R i) = boundary τ (Row.position M i) := by
    simp only [R, weighted_add, weighted_ramp, boundary]
  simp_rw [hR] at H
  norm_num [weighted, Row.windows, Row.beta, k] at H
  linarith only [H]

end

end ErdosSwarm.Erdos530Gap78.WindowSigned
