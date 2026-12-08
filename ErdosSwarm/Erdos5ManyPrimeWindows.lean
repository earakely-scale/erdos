import ErdosSwarm.Erdos5LogWindowMean
import ErdosSwarm.Erdos5PairWindowDensity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast

/-!
# Many primes in logarithmic windows

For every `c ≥ 1`, a fixed positive proportion of integer starts `x` have at least
`(log 2 / 8) c` primes in `(x, x + c log x]`. The proportion is uniform in `c`.
Taking `c = (8 / log 2) k` gives the same lower density for windows containing
at least `k` primes.

The normalized first moment and Chebyshev's lower bound give at least
`(log 2 / 4) c X` prime incidences at starts below `X`. The fixed-length factorial
moment bounds their second moment, since `n² ≤ 1 + 4 choose(n, 2)`. Cauchy–Schwarz
on the starts above half the mean then gives the lower density.
-/

open Filter Finset Real
open scoped Classical Topology

namespace ErdosSwarm.Erdos5

private theorem eventually_logWindowPrimeSum_ge {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, log 2 / 4 * c * X ≤ (logWindowPrimeSum c X : ℝ) := by
  have hshift : Tendsto (fun X : ℕ => (X : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun X : ℕ => log ((X : ℝ) + 1) / X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  filter_upwards [(tendsto_logWindowPrimeSum_div hc.le).eventually_const_lt (half_lt_self hc),
    hlog.eventually_lt_const (show 0 < log 2 / 2 by positivity), eventually_gt_atTop (1 : ℕ)]
    with X hmean hsmall hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hXpos := zero_lt_one.trans hX'
  have hπ : log 2 / 2 * X ≤ (X.primeCounting : ℝ) * log X := by
    linarith [(div_le_iff₀ (log_pos hX')).mp (Chebyshev.pi_ge X), (div_lt_iff₀ hXpos).mp hsmall]
  have hπpos : 0 < (X.primeCounting : ℝ) * log X :=
    (by positivity : 0 < log 2 / 2 * (X : ℝ)).trans_le hπ
  calc
    log 2 / 4 * c * X = (c / 2) * (log 2 / 2 * X) := by ring
    _ ≤ (c / 2) * ((X.primeCounting : ℝ) * log X) := mul_le_mul_of_nonneg_left hπ (half_pos hc).le
    _ ≤ _ := ((lt_div_iff₀ hπpos).mp hmean).le

private theorem exists_logWindow_square_sum_bound :
    ∃ K > (0 : ℝ), ∀ c ≥ (1 : ℝ), ∀ᶠ X : ℕ in atTop,
      ∑ x ∈ range X, (primesInWindow x ⌊c * log x⌋₊ : ℝ) ^ 2 ≤ K * c ^ 2 * X := by
  obtain ⟨C, hC, hpairs⟩ := exists_sum_choose_two_le
  refine ⟨1 + 4 * C, by positivity, fun c hc => ?_⟩
  have hcpos := zero_lt_one.trans_le hc
  filter_upwards [hpairs c hcpos] with X hpair
  let H := ⌊c * log X⌋₊
  have hpoint (x : ℕ) (hx : x ∈ range X) :
      (primesInWindow x ⌊c * log x⌋₊ : ℝ) ^ 2 ≤ 1 + 4 * ((primesInWindow x H).choose 2 : ℝ) := by
    have hlog : log x ≤ log X := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simpa using log_natCast_nonneg X
      · exact log_le_log (Nat.cast_pos.mpr hxpos) (Nat.cast_le.mpr (mem_range.mp hx).le)
    have hwidth : ⌊c * log x⌋₊ ≤ H := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog hcpos.le)
    have hcount : primesInWindow x ⌊c * log x⌋₊ ≤ primesInWindow x H :=
      card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.add_le_add_left hwidth x)))
    calc
      _ ≤ (primesInWindow x H : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcount) 2
      _ ≤ _ := by
        rw [Nat.cast_choose_two]
        nlinarith [sq_nonneg ((primesInWindow x H : ℝ) - 1)]
  have hXle : (X : ℝ) ≤ c ^ 2 * X := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n := 2)) (Nat.cast_nonneg (α := ℝ) X)
  calc
    _ ≤ ∑ x ∈ range X, (1 + 4 * ((primesInWindow x H).choose 2 : ℝ)) := sum_le_sum hpoint
    _ = (X : ℝ) + 4 * ∑ x ∈ range X, ((primesInWindow x H).choose 2 : ℝ) := by
      simp [sum_add_distrib, mul_sum]
    _ ≤ c ^ 2 * X + 4 * (C * c ^ 2 * X) :=
      add_le_add hXle (mul_le_mul_of_nonneg_left hpair (by norm_num))
    _ = _ := by ring

/-- Starts below the threshold contribute at most `t X` to the first moment.
Cauchy–Schwarz bounds the remaining mass using the number of selected starts. -/
private theorem le_partialDensity_of_moments {f : ℕ → ℝ} {t M : ℝ} {X : ℕ}
    (ht : 0 ≤ t) (hM : 0 < M) (hX : 0 < X)
    (hfirst : 2 * t * X ≤ ∑ x ∈ range X, f x)
    (hsecond : ∑ x ∈ range X, (f x) ^ 2 ≤ M * X) :
    t ^ 2 / M ≤ {x : ℕ | t ≤ f x}.partialDensity Set.univ X := by
  let S := (range X).filter fun x => t ≤ f x
  have hmass : t * X ≤ ∑ x ∈ S, f x := by
    have hsplit : ∑ x ∈ range X, f x ≤ ∑ x ∈ range X, ((if t ≤ f x then f x else 0) + t) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · linarith
      · linarith [lt_of_not_ge hx]
    rw [sum_add_distrib, ← sum_filter, sum_const, card_range, nsmul_eq_mul] at hsplit
    dsimp only [S]
    linarith
  have hsq : (t * X) ^ 2 ≤ (S.card : ℝ) * (M * X) := calc
    _ ≤ (∑ x ∈ S, f x) ^ 2 := pow_le_pow_left₀ (mul_nonneg ht (Nat.cast_nonneg _)) hmass 2
    _ ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ => sq_nonneg (f x))).trans hsecond)
      (Nat.cast_nonneg _)
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  rw [partialDensity_univ_eq]
  change t ^ 2 / M ≤ (S.card : ℝ) / X
  rw [div_le_div_iff₀ hM hX']
  apply (mul_le_mul_iff_left₀ hX').mp
  linarith only [hsq]

/-- The same positive lower density works for every coefficient `c ≥ 1`. -/
theorem exists_lowerDensity_primeWindows_fraction :
    ∃ d > (0 : ℝ), ∀ c ≥ (1 : ℝ),
      d ≤ {x : ℕ | log 2 / 8 * c ≤ (primesInWindow x ⌊c * log x⌋₊ : ℝ)}.lowerDensity Set.univ := by
  obtain ⟨K, hK, hsquares⟩ := exists_logWindow_square_sum_bound
  let a := log 2 / 8
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a ^ 2 / K, by positivity, fun c hc => ?_⟩
  have hcpos := zero_lt_one.trans_le hc
  let P (x : ℕ) : ℝ := primesInWindow x ⌊c * log x⌋₊
  let A : Set ℕ := {x | a * c ≤ P x}
  change a ^ 2 / K ≤ A.lowerDensity Set.univ
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (A.partialDensity_le_one Set.univ))
  filter_upwards [eventually_logWindowPrimeSum_ge hcpos, hsquares c hc, eventually_gt_atTop (0 : ℕ)]
    with X hfirst hsecond hX
  have hmean : 2 * (a * c) * X ≤ ∑ x ∈ range X, P x := by
    calc
      _ = log 2 / 4 * c * X := by dsimp [a]; ring
      _ ≤ (logWindowPrimeSum c X : ℝ) := hfirst
      _ = _ := by simp [logWindowPrimeSum, P]
  calc
    a ^ 2 / K = (a * c) ^ 2 / (K * c ^ 2) := by field_simp [hK.ne', hcpos.ne']
    _ ≤ A.partialDensity Set.univ X :=
      le_partialDensity_of_moments (mul_pos ha hcpos).le (by positivity) hX hmean hsecond

/-- One lower density works both for a fixed fraction of `c` and for at least `k`
primes in a window of length `B k log x`, uniformly for all `c ≥ 1` and `k ≥ 1`. -/
theorem exists_uniform_lowerDensity_manyPrimeWindows :
    ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∃ d > (0 : ℝ),
      (∀ c ≥ (1 : ℝ), d ≤
        {x : ℕ | a * c ≤ (primesInWindow x ⌊c * log x⌋₊ : ℝ)}.lowerDensity Set.univ) ∧
      ∀ k : ℕ, 1 ≤ k → d ≤
        {x : ℕ | k ≤ primesInWindow x ⌊B * k * log x⌋₊}.lowerDensity Set.univ := by
  obtain ⟨d, hd, h⟩ := exists_lowerDensity_primeWindows_fraction
  let a := log 2 / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨a, ha, a⁻¹, inv_pos.mpr ha, d, hd, h, fun k hk => ?_⟩
  have hcoef : 1 ≤ a⁻¹ * (k : ℝ) :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ ha).mpr ha₁) (Nat.one_le_cast.mpr hk)
  have hscaled := h (a⁻¹ * k) hcoef
  change d ≤ {x : ℕ | a * (a⁻¹ * k) ≤
    (primesInWindow x ⌊a⁻¹ * k * log x⌋₊ : ℝ)}.lowerDensity Set.univ at hscaled
  simpa only [← mul_assoc a, mul_inv_cancel₀ ha.ne', one_mul, Nat.cast_le] using hscaled

end ErdosSwarm.Erdos5
