import ErdosSwarm.Erdos5LogWindowMean
import ErdosSwarm.Erdos5PairWindowDensity

/-!
# Exactly one prime in a short logarithmic window

For a window starting at an integer `x`, write `P` for the number of primes in
`(x, x + c log x]`. Summing `P` over starts below `X` gives the first moment
from `Erdos5LogWindowMean`. Counting only the starts with `P = 1` loses at most
twice the sum of `P.choose 2`, which `Erdos5PairWindowDensity` bounds by
`O(c² X)`. The count of nonempty windows lies between these two counts.

After dividing by `π(X) log X`, each count differs from `c` by at most
`K c²` for every fixed `c > 0` and all sufficiently large `X`. Chebyshev's
lower bound then gives a lower natural density proportional to `c` for the
starts with exactly one prime when `c` is small.
-/

open Filter Finset Real
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- Number of starts below `X` with exactly one prime in `(x, x + c log x]`. -/
noncomputable def singlePrimeWindowCount (c : ℝ) (X : ℕ) : ℕ :=
  ((range X).filter fun x => primesInWindow x ⌊c * log x⌋₊ = 1).card

/-- Number of starts below `X` with at least one prime in `(x, x + c log x]`. -/
noncomputable def nonemptyLogWindowCount (c : ℝ) (X : ℕ) : ℕ :=
  ((range X).filter fun x => 1 ≤ primesInWindow x ⌊c * log x⌋₊).card

private theorem count_bounds (P : ℕ → ℕ) (X : ℕ) :
    ((range X).filter (fun x => P x = 1)).card ≤ ((range X).filter (fun x => 1 ≤ P x)).card ∧
    ((range X).filter (fun x => 1 ≤ P x)).card ≤ ∑ x ∈ range X, P x ∧
    ∑ x ∈ range X, P x ≤ ((range X).filter (fun x => P x = 1)).card +
      2 * ∑ x ∈ range X, (P x).choose 2 := by
  refine ⟨card_le_card (monotone_filter_right _ fun _ _ h => h.ge), ?_, ?_⟩
  · rw [card_filter]
    exact sum_le_sum fun x _ => by split_ifs <;> omega
  · rw [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    match P x with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      omega

/-- The fixed horizon at `X` majorizes every shorter logarithmic window,
including the start `x = 0`, where `log 0 = 0`. -/
private theorem logWindow_pair_le_fixed {c : ℝ} (hc : 0 ≤ c) (X : ℕ) :
    ∑ x ∈ range X, (primesInWindow x ⌊c * log x⌋₊).choose 2 ≤
      ∑ x ∈ range X, (primesInWindow x ⌊c * log X⌋₊).choose 2 := by
  refine sum_le_sum fun x hx => Nat.choose_le_choose 2 (card_le_card (filter_subset_filter _ ?_))
  apply Ioc_subset_Ioc_right
  apply Nat.add_le_add_left
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ hc
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · simpa using log_natCast_nonneg X
  · exact log_le_log (by exact_mod_cast hpos) (by exact_mod_cast (mem_range.mp hx).le)

private theorem eventually_primeCounting_log_lower :
    ∀ᶠ X : ℕ in atTop, (log 2 / 2) * X ≤ (X.primeCounting : ℝ) * log X := by
  have hshift : Tendsto (fun X : ℕ => (X : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun X : ℕ => log ((X : ℝ) + 1) / X) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  filter_upwards [herr.eventually_lt_const (show 0 < log 2 / 2 by positivity),
    eventually_gt_atTop (1 : ℕ)] with X hsmall hX
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hπ := (div_le_iff₀ (log_pos hX')).mp (Chebyshev.pi_ge X)
  linarith [(div_lt_iff₀ (zero_lt_one.trans hX')).mp hsmall]

/-- Both normalized counts have a quadratic error with one absolute constant. -/
theorem exists_logWindowCount_quadratic_error :
    ∃ K > (0 : ℝ), ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
      |(singlePrimeWindowCount c X : ℝ) / (X.primeCounting * log X) - c| ≤ K * c ^ 2 ∧
      |(nonemptyLogWindowCount c X : ℝ) / (X.primeCounting * log X) - c| ≤ K * c ^ 2 := by
  obtain ⟨C, hC, hpair⟩ := exists_sum_choose_two_le
  let b := log 2 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨1 + 2 * C / b, by positivity, fun c hc => ?_⟩
  have hmean := (Metric.tendsto_nhds.mp (tendsto_logWindowPrimeSum_div hc.le))
    (c ^ 2) (by positivity)
  filter_upwards [hmean, hpair c hc, eventually_primeCounting_log_lower,
    eventually_gt_atTop (0 : ℕ)] with X hmeanX hpairs hden hX
  let D := (X.primeCounting : ℝ) * log X
  have hden' : b * X ≤ D := hden
  have hD : 0 < D := (mul_pos hb (Nat.cast_pos.mpr hX)).trans_le hden'
  obtain ⟨hone, hnonempty, hsum⟩ := count_bounds (fun x => primesInWindow x ⌊c * log x⌋₊) X
  have hUV : (singlePrimeWindowCount c X : ℝ) / D ≤ (nonemptyLogWindowCount c X : ℝ) / D :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hone) hD.le
  have hVS : (nonemptyLogWindowCount c X : ℝ) / D ≤ (logWindowPrimeSum c X : ℝ) / D :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hnonempty) hD.le
  have hsum' : (logWindowPrimeSum c X : ℝ) ≤ singlePrimeWindowCount c X +
      2 * (∑ x ∈ range X, ((primesInWindow x ⌊c * log X⌋₊).choose 2 : ℝ)) := by
    exact_mod_cast hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (logWindow_pair_le_fixed hc.le X)) _)
  have hloss : 2 * (C * c ^ 2 * X) ≤ (2 * C / b * c ^ 2) * D := by
    calc
      _ = (2 * C / b * c ^ 2) * (b * X) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hden' (by positivity)
  have hSU : (logWindowPrimeSum c X : ℝ) / D ≤
      (singlePrimeWindowCount c X : ℝ) / D + 2 * C / b * c ^ 2 := by
    apply (div_le_iff₀ hD).mpr
    rw [add_mul, div_mul_cancel₀ _ hD.ne']
    exact hsum'.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hpairs (by norm_num :
      (0 : ℝ) ≤ 2)).trans hloss))
  change dist ((logWindowPrimeSum c X : ℝ) / D) c < c ^ 2 at hmeanX
  rw [Real.dist_eq, abs_lt] at hmeanX
  change |(singlePrimeWindowCount c X : ℝ) / D - c| ≤ _ ∧
    |(nonemptyLogWindowCount c X : ℝ) / D - c| ≤ _
  have hpos : 0 ≤ 2 * C / b * c ^ 2 := by positivity
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Exactly-one starts have lower natural density at least `a c` at all
sufficiently small positive coefficients, with `a` independent of `c`. -/
theorem exists_singlePrimeWindow_lowerDensity :
    ∃ a > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo (0 : ℝ) c₀,
      a * c ≤ {x : ℕ | primesInWindow x ⌊c * log x⌋₊ = 1}.lowerDensity Set.univ := by
  classical
  obtain ⟨K, hK, hcounts⟩ := exists_logWindowCount_quadratic_error
  let b := log 2 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b / 2, by positivity, 1 / (2 * K), by positivity, fun c hc => ?_⟩
  have hcK := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp hc.2
  have hquad : K * c ^ 2 ≤ c / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcK.le hc.1.le]
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (Set.partialDensity_le_one _ Set.univ)) ?_
  filter_upwards [hcounts c hc.1, eventually_primeCounting_log_lower,
    eventually_gt_atTop (0 : ℕ)] with X hcount hden hX
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hD : 0 < (X.primeCounting : ℝ) * log X := (mul_pos hb hX').trans_le hden
  have hhalf : c / 2 ≤ (singlePrimeWindowCount c X : ℝ) / (X.primeCounting * log X) := by
    linarith [(abs_le.mp hcount.1).1]
  rw [partialDensity_univ_eq, le_div_iff₀ hX']
  have hcard : b / 2 * c * X ≤ (singlePrimeWindowCount c X : ℝ) := calc
    _ = c / 2 * (b * X) := by ring
    _ ≤ c / 2 * (X.primeCounting * log X) := mul_le_mul_of_nonneg_left hden (by linarith [hc.1])
    _ ≤ _ := (le_div_iff₀ hD).mp hhalf
  simpa only [Set.mem_ofPred_eq, singlePrimeWindowCount] using hcard

end ErdosSwarm.Erdos5
