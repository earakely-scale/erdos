import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# Deletion probabilities for the 0.9295 row of Erdős #530 (T1–T3, H1)

The briefs T1, T2–T3 and H1 of `PLAN.md`, with the statements of `Plan.lean`. They are
Gap93's `Probability.lean` at this row (`Data.lean`: `δ = 97951/720000`, `η = 2·10⁻⁷`,
`γ = 2·10⁻⁶`, `L₁ = 17·2^64`, `L = 2^44`, `m₀ = 2^240`, tilt `1 + 1/64000`, rate `10⁻¹¹`).

* T1 `count_rate`: the cover, the two record terms and `log (M+1)` stay below `rate · m`,
  using `(log m)^4 ≤ m/10^45` from `m ≥ 2^240`. The final record term
  `f (1 + log (A/f)) < 2.77·10⁻¹²` dominates (`rows.py`).
* T2 `tilt_rate`: in exact rationals, Gap78's cubic logarithm enclosures (error below
  `10⁻¹⁹`) give `(κ - f) log y - (1 + η) log (1 + q (y - 1)) > 1.42026·10⁻¹¹ ≥ rate`
  at `y = 1 + 1/64000`.
* T3 `leaf_tail`: Gap78's graph tail `IndepTail` at that tilt.
* H1 `exact_size_mass`: for a host of `⌊N/q⌋` points, the binomial survivor count takes
  its most likely value at `N`. The argument is Gap93's, stated here for any deletion
  probability `0 < p < 1` (`exact_size_mass_of_lt_one`).
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (sampleCost sampleRate recordFrac capA survivors)

noncomputable section

/- ## T1 -/

/-- From `2^240` on, `(log x)^4 ≤ x / 10^45`: `x = exp (log x) ≥ (log x)^70 / 70!` and
`log x ≥ 240 log 2 > 166`. -/
theorem log_pow_four_le_of_240 {x : ℝ} (hx : (2 : ℝ) ^ 240 ≤ x) :
    Real.log x ^ 4 ≤ x / 10 ^ 45 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hu : 166 ≤ Real.log x := by
    have h1 : Real.log ((2 : ℝ) ^ 240) ≤ Real.log x := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hexp := Real.pow_div_factorial_le_exp (Real.log x) (by linarith) 70
  rw [Real.exp_log hx0, div_le_iff₀ (by positivity)] at hexp
  have hpow : (166 : ℝ) ^ 66 ≤ Real.log x ^ 66 := pow_le_pow_left₀ (by norm_num) hu 66
  have h4 : 0 ≤ Real.log x ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpow h4
  have h70 : Real.log x ^ 70 = Real.log x ^ 4 * Real.log x ^ 66 := by ring
  rw [h70] at hexp
  have hfac : ((Nat.factorial 70 : ℕ) : ℝ) ≤ 166 ^ 66 / 10 ^ 45 := by
    norm_num [Nat.factorial]
  have hx' : x * ((Nat.factorial 70 : ℕ) : ℝ) ≤ x * (166 ^ 66 / 10 ^ 45) :=
    mul_le_mul_of_nonneg_left hfac hx0.le
  have key : Real.log x ^ 4 * 166 ^ 66 ≤ x / 10 ^ 45 * 166 ^ 66 := by
    calc Real.log x ^ 4 * 166 ^ 66 ≤ Real.log x ^ 4 * Real.log x ^ 66 := hmul
      _ ≤ x * ((Nat.factorial 70 : ℕ) : ℝ) := hexp
      _ ≤ x * (166 ^ 66 / 10 ^ 45) := hx'
      _ = x / 10 ^ 45 * 166 ^ 66 := by ring
  exact le_of_mul_le_mul_right key (by positivity)

/-- `log (L₁/18) ≤ 64 log 2`, since `L₁/18 = 17·2^64/18 ≤ 2^64`. -/
theorem log_firstLevel_le : Real.log ((firstLevel : ℝ) / 18) ≤ 64 * 0.6931471808 := by
  have hpos : (0 : ℝ) < (firstLevel : ℝ) / 18 := by norm_num [firstLevel]
  have hle : (firstLevel : ℝ) / 18 ≤ 2 ^ 64 := by norm_num [firstLevel]
  have h2 := Real.log_two_lt_d9
  calc Real.log ((firstLevel : ℝ) / 18) ≤ Real.log (2 ^ 64) := Real.log_le_log hpos hle
    _ = 64 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ _ := by linarith

/-- `log (A/f) ≤ 44 log 2 + 1/4`, since `A/f ≤ (5/4)·2^44` (`A/f ≈ 1.2413·2^44`). -/
theorem log_capA_div_finalFrac_le : Real.log (capA / finalFrac) ≤ 44 * 0.6931471808 + 1 / 4 := by
  have hpos : 0 < capA / finalFrac := by
    norm_num [capA, finalFrac, recordFrac, lastLevel]
  have hle : capA / finalFrac ≤ 2 ^ 44 * (5 / 4) := by
    norm_num [capA, finalFrac, recordFrac, lastLevel]
  have h2 := Real.log_two_lt_d9
  have h54 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  calc Real.log (capA / finalFrac) ≤ Real.log (2 ^ 44 * (5 / 4)) := Real.log_le_log hpos hle
    _ = 44 * Real.log 2 + Real.log (5 / 4) := by
        rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
    _ ≤ _ := by linarith

/-- T1. Both record counts, the cover and the factor `M+1` stay below the rate. -/
theorem count_rate {M : ℕ} (hm : LargeHost M) :
    sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) + finalCost M +
      Real.log ((M : ℝ) + 1) < rate * m M := by
  unfold finalCost sampleCost
  set x := m M with hxdef
  set p := sampleRate M with hpdef
  have hx : (2 : ℝ) ^ 240 ≤ x := hm
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hMx : (M : ℝ) = x ^ 2 := by rw [hxdef, m, Real.sq_sqrt (Nat.cast_nonneg M)]
  set u := Real.log x with hudef
  have hlogM : Real.log M = 2 * u := by rw [hMx, Real.log_pow]; push_cast; ring
  have hu : 166 ≤ u := by
    have h1 : Real.log ((2 : ℝ) ^ 240) ≤ u := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hu4 : u ^ 4 ≤ x / 10 ^ 45 := log_pow_four_le_of_240 hx
  -- the sample rate: `p^3 = 24576 log M / m`, so `p log m ≤ 10^-13`
  have hX : 0 ≤ 24576 * Real.log M / x := by rw [hlogM]; positivity
  have hp0 : 0 ≤ p := Real.rpow_nonneg hX _
  have hp3 : p ^ 3 = 24576 * Real.log M / x := by
    rw [hpdef, sampleRate, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hX (by norm_num)
  have hpu : p * u ≤ 1 / 10 ^ 13 := by
    have h3 : (p * u) ^ 3 ≤ (1 / 10 ^ 13) ^ 3 := by
      rw [mul_pow, hp3, hlogM, div_mul_eq_mul_div, div_le_iff₀ hx0]
      nlinarith [hu4]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hfl : (⌊2 * p * x⌋₊ : ℝ) ≤ 2 * p * x := Nat.floor_le (by positivity)
  have hsample : ((⌊2 * p * x⌋₊ : ℝ) + 1) * Real.log M ≤ 4 * (p * u) * x + 2 * u := by
    rw [hlogM]
    nlinarith
  have hM2 : (2 : ℝ) ≤ M := by
    rw [hMx]
    nlinarith
  have hmode : Real.log ((M : ℝ) + 1) ≤ 4 * u := by
    have hsq : (M : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by nlinarith
    calc Real.log ((M : ℝ) + 1) ≤ Real.log ((M : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hsq
      _ = 4 * u := by rw [Real.log_pow, hlogM]; push_cast; ring
  have hu_small : u ≤ x / 10 ^ 40 := by
    have hu3 : (166 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
    nlinarith
  -- the two record terms
  have hfirst := log_firstLevel_le
  have hfinal := log_capA_div_finalFrac_le
  have hf1 : 0 ≤ firstFrac := by norm_num [firstFrac, firstLevel]
  have hff : 0 ≤ finalFrac := by norm_num [finalFrac, recordFrac, capA, lastLevel]
  have hA : firstFrac * x * (1 + Real.log ((firstLevel : ℝ) / 18)) ≤
      firstFrac * x * (1 + 64 * 0.6931471808) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : finalFrac * x * (1 + Real.log (capA / finalFrac)) ≤
      finalFrac * x * (1 + (44 * 0.6931471808 + 1 / 4)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC : 4 * (p * u) * x ≤ 4 * (1 / 10 ^ 13) * x := by
    have := mul_le_mul_of_nonneg_right hpu hx0.le
    linarith
  have hconst : firstFrac * (1 + 64 * 0.6931471808) +
      finalFrac * (1 + (44 * 0.6931471808 + 1 / 4)) + 4 / 10 ^ 13 + 6 / 10 ^ 40 < rate := by
    norm_num [firstFrac, firstLevel, finalFrac, recordFrac, capA, lastLevel, rate]
  have hE := mul_lt_mul_of_pos_right hconst hx0
  linarith

/- ## T2–T3 -/

open private log_cubic_bounds from ErdosSwarm.Erdos530Gap78.Parameters in
/-- T2. The tilt exponent exceeds the rate, using Gap78's logarithm enclosures
(`log y ≥ 1.5624877930959·10⁻⁵`, `log (1 + q (y-1)) ≤ 1.3499236141847·10⁻⁵`). -/
theorem tilt_rate :
    rate ≤ (kappa - finalFrac) * Real.log tilt - (1 + eta) * Real.log (1 + q * (tilt - 1)) := by
  have ht : 15624877930959 / 10 ^ 18 ≤ Real.log tilt :=
    le_trans (by norm_num [tilt]) (log_cubic_bounds (z := tilt) (by norm_num [tilt])
      (by norm_num [tilt])).1
  have hA : Real.log (1 + q * (tilt - 1)) ≤ 13499236141847 / 10 ^ 18 :=
    (log_cubic_bounds (z := 1 + q * (tilt - 1)) (by norm_num [q, delta, tilt])
      (by norm_num [q, delta, tilt])).2.trans (by norm_num [q, delta, tilt])
  have hpos : 0 ≤ kappa - finalFrac := by
    norm_num [kappa, q, delta, gamma, finalFrac, recordFrac, capA, lastLevel]
  calc rate ≤ (kappa - finalFrac) * (15624877930959 / 10 ^ 18) -
          (1 + eta) * (13499236141847 / 10 ^ 18) := by
        norm_num [rate, kappa, q, delta, gamma, eta, finalFrac, recordFrac, capA, lastLevel]
       _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left ht hpos)
         (mul_le_mul_of_nonneg_left hA (by norm_num [eta]))

/-- T3 from T2: the accepted graph tail at the rational tilt. -/
theorem leaf_tail_of_rate (h : Erdos530Gap78.IndepTail) (hr : type_of% @tilt_rate) :
    LeafTail := by
  classical
  intro M hm U hU G a hwidth
  let t := (kappa - finalFrac) * m M
  let A := 1 - q + q * tilt
  let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
  have hA : 0 < A := by norm_num [A, q, delta, tilt]
  have hB : 0 < B := by norm_num [B, q, delta, tilt]
  have hy : 1 < tilt := by norm_num [tilt]
  have hy₀ := zero_lt_one.trans hy
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by norm_num [A, q, delta, tilt])
  have hlogRatio : Real.log (B / A) ≤ (delta : ℝ) * Real.log A := calc
    Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos (div_pos hB hA)
    _ = (delta : ℝ) * (1 - A⁻¹) := by norm_num [A, B, q, delta, tilt]
    _ ≤ (delta : ℝ) * Real.log A :=
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hA) delta.2.1
  have hdiff : 0 ≤ (U.card : ℝ) - a := by
    obtain ⟨J, hJU, _, hcard⟩ := Erdos530Gap78.exists_indep_card_eq G U
    exact sub_nonneg.mpr (Nat.cast_le.mpr (hcard ▸ card_le_card hJU))
  apply (h hU G delta (by norm_num [delta]) (by norm_num [delta]) hy t).trans
  change tilt ^ (-t) * (A ^ 2 / B) ^ (G.induce (U : Set ℕ)).indepNum *
    (B / A) ^ U.card ≤ Real.exp (-rate * m M)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  have hsplit : Real.log (A ^ 2 / B) = Real.log A - Real.log (B / A) := by
    rw [Real.log_div (pow_pos hA 2).ne' hB.ne', Real.log_pow, Real.log_div hB.ne' hA.ne']
    push_cast
    ring
  calc
    _ = -t * Real.log tilt + a * Real.log A + ((U.card : ℝ) - a) * Real.log (B / A) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hy₀, Real.log_pow, Real.log_pow, hsplit]
      dsimp only [a]
      ring
    _ ≤ -t * Real.log tilt + (a + (delta : ℝ) * ((U.card : ℝ) - a)) * Real.log A := by
      linarith only [mul_le_mul_of_nonneg_left hlogRatio hdiff]
    _ ≤ -t * Real.log tilt + ((1 + eta) * m M) * Real.log A := by gcongr
    _ ≤ -rate * m M := by
      have hrate := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg M)
      have hAeq : 1 + q * (tilt - 1) = A := by dsimp [A]; ring
      rw [hAeq] at hrate
      dsimp only [t]
      linarith only [hrate]

/-- T2–T3 with the new tilt, from Gap78's `IndepTail` (the `Plan.lean` brief). -/
theorem leaf_tail (h : Erdos530Gap78.IndepTail) : LeafTail :=
  leaf_tail_of_rate h tilt_rate

/- ## H1 -/

/-- Probability of retaining exactly `k` of `M` points, each deleted with probability `p`. -/
private def binomialMass (p : unitInterval) (M k : ℕ) : ℝ :=
  (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k) * M.choose k

private theorem survivor_card_mass (p : unitInterval) (M k : ℕ) :
    (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} = binomialMass p M k := by
  classical
  let family := (host M).powersetCard k
  let μ := deletionLaw (host M) p
  have hpre : (survivors M) ⁻¹' (family : Set (Finset ℕ)) = {ω | (survivors M ω).card = k} := by
    ext ω
    change survivors M ω ∈ (host M).powersetCard k ↔ (survivors M ω).card = k
    exact mem_powersetCard.trans (and_iff_right sdiff_subset)
  have hcard : (host M).card = M := by simp [host, Nat.card_Icc]
  calc
    _ = μ.real ((survivors M) ⁻¹' (family : Set (Finset ℕ))) := by rw [hpre]
    _ = ∑ S ∈ family, μ.real ((survivors M) ⁻¹' {S}) :=
      (sum_measureReal_preimage_singleton family (fun _ _ => (Set.toFinite _).measurableSet)).symm
    _ = ∑ _S ∈ family, (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hsub, hSk⟩ := mem_powersetCard.mp hS
      simpa only [μ, survivors, Set.preimage, Set.mem_singleton_iff, hSk, hcard] using
        Erdos530Gap78.prob_retained_eq (Subset.rfl : host M ⊆ host M) hsub p
    _ = binomialMass p M k := by
      simp [binomialMass, family, hcard, nsmul_eq_mul, mul_comm]

/-- The sign change of consecutive binomial masses occurs at `(M+1)(1-p)`. -/
private theorem binomialMass_step (p : unitInterval) {M k : ℕ} (hk : k < M) :
    (binomialMass p M (k + 1) - binomialMass p M k) * ((k : ℝ) + 1) =
      (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - (k + 1)) * M.choose k *
        (((M : ℝ) + 1) * (1 - (p : ℝ)) - (k + 1)) := by
  have hchoose : (M.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = M.choose k * ((M : ℝ) - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq M k
  have hrem : M - k = M - (k + 1) + 1 := by omega
  unfold binomialMass
  rw [hrem, pow_succ (p : ℝ), pow_succ (1 - (p : ℝ))]
  calc
    _ = (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - (k + 1)) *
        ((1 - (p : ℝ)) * (M.choose (k + 1) * ((k : ℝ) + 1)) -
          (p : ℝ) * M.choose k * (k + 1)) := by ring
    _ = _ := by rw [hchoose]; ring

/-- Gap93's H1 argument for any deletion probability `0 < p < 1`: for `M = ⌊N/(1-p)⌋`, the
mode of the survivor count is `N`, and its mass is at least the average of the `M+1`
possible masses. -/
theorem exact_size_mass_of_lt_one (p : unitInterval) (hp : (p : ℝ) < 1) (N : ℕ) :
    let M := ⌊(N : ℝ) / (1 - (p : ℝ))⌋₊
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) p).real {ω | (survivors M ω).card = N} := by
  intro M
  set r := 1 - (p : ℝ) with hrdef
  have hq : 0 < r := by rw [hrdef]; linarith
  have hd : 0 ≤ (p : ℝ) := p.2.1
  have hq₁ : r ≤ 1 := by rw [hrdef]; linarith
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) hq₁)
  have hlo : (N : ℝ) < ((M : ℝ) + 1) * r :=
    (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  have hhi : ((M : ℝ) + 1) * r ≤ (N : ℝ) + 1 := by
    have hfloor : (M : ℝ) * r ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
    linarith only [hfloor, hq₁]
  have hup : MonotoneOn (binomialMass p M) (Set.Iic N) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro k _ _ hk
    change k + 1 ≤ N at hk
    change binomialMass p M k ≤ binomialMass p M (k + 1)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left (b := (k : ℝ) + 1) _ (by positivity)
    rw [binomialMass_step p (lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans hNM)), ← hrdef]
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hk'.trans hlo.le))
  have hdown : AntitoneOn (binomialMass p M) (Set.Icc N M) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro k _ hk hk'
    change binomialMass p M (k + 1) ≤ binomialMass p M k
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left (b := (k : ℝ) + 1) _ (by positivity)
    rw [binomialMass_step p (show k < M from hk'.2), ← hrdef]
    have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk.1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by linarith))
  have hsum : (∑ k ∈ range (M + 1), binomialMass p M k) = 1 := by
    simp only [binomialMass, ← add_pow, sub_add_cancel, one_pow]
  rw [survivor_card_mass, div_le_iff₀ (by positivity)]
  calc
    (1 : ℝ) = ∑ k ∈ range (M + 1), binomialMass p M k := hsum.symm
    _ ≤ ∑ _k ∈ range (M + 1), binomialMass p M N := by
      apply sum_le_sum
      intro k hk
      have hkM : k ≤ M := Nat.le_of_lt_succ (mem_range.mp hk)
      rcases le_total k N with h | h
      · exact hup h (le_refl N) h
      · exact hdown ⟨le_refl N, hNM⟩ ⟨h, hkM⟩ h
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- H1, Gap93's `exact_size_mass` with the new `q`. -/
theorem exact_size_mass (N : ℕ) :
    1 / ((host9295 N : ℝ) + 1) ≤
      (deletionLaw (host (host9295 N)) delta).real
        {ω | (survivors (host9295 N) ω).card = N} :=
  exact_size_mass_of_lt_one delta (by norm_num [delta]) N

end

end ErdosSwarm.Erdos530Gap9295
