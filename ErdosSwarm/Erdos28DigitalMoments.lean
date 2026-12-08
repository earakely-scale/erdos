import ErdosSwarm.Erdos28DigitalBasis
import ErdosSwarm.Erdos28RadixMoments

/-!
# Moments of the digital additive basis for Erdős problem 28

The base-four basis `digitalBasis` has two ordered representations on a set
of density one. On prefixes of length `4^k`, the mean tends to `15/4` and the
mean square is at least `(3/2)^k`. The unique mixed decomposition contributes
one pair in each orientation. The two classes of summands share zero, so their
generating series count zero twice.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Topology

local notation "C" => radixCantor
local notation "D" => (fun x : ℕ => 2 * x) '' radixCantor

private theorem zero_mem_cantor : 0 ∈ C := by simp [radixCantor, baseFourDigitsLT]

private theorem eq_zero_of_mem_both {n : ℕ} (hn : n ∈ C) (hd : n ∈ D) : n = 0 := by
  obtain ⟨y, hy, hny⟩ := hd
  have h := (existsUnique_radixCantor_mixed n).unique
    (y₁ := (n, 0)) (y₂ := (0, y))
    ⟨hn, zero_mem_cantor, by simp⟩ ⟨zero_mem_cantor, hy, by simpa using hny⟩
  exact (Prod.mk.inj h).1

private noncomputable def repSeries (S : Set ℕ) : PowerSeries ℕ :=
  PowerSeries.mk (Set.indicatorOne S)

private theorem coeff_repSeries (S : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (repSeries S) = if n ∈ S then 1 else 0 := by
  simp [repSeries, Set.indicatorOne, Set.indicator]

private theorem series_union :
    repSeries digitalBasis + 1 = repSeries C + repSeries D := by
  apply PowerSeries.ext
  intro n
  rw [map_add, map_add, PowerSeries.coeff_one]
  simp only [coeff_repSeries, digitalBasis, Set.mem_union]
  by_cases hn : n = 0
  · subst n
    have hd : 0 ∈ D := ⟨0, zero_mem_cantor, rfl⟩
    simp [zero_mem_cantor, hd]
  · by_cases hc : n ∈ C <;> by_cases hd : n ∈ D
    · exact (hn (eq_zero_of_mem_both hc hd)).elim
    all_goals simp [hn, hc, hd]

private theorem coeff_mixed (n : ℕ) :
    PowerSeries.coeff n (repSeries C * repSeries D) = 1 := by
  calc
    _ = ((antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ C ∧ p.2 ∈ D)).card := by
      rw [PowerSeries.coeff_mul, card_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hc : p.1 ∈ C <;> by_cases hd : p.2 ∈ D <;> simp [coeff_repSeries, hc, hd]
    _ = 1 := by
      apply card_eq_one_iff_existsUnique.mpr
      obtain ⟨⟨x, y⟩, ⟨hx, hy, hsum⟩, hu⟩ := existsUnique_radixCantor_mixed n
      refine ⟨(x, 2 * y), mem_filter.mpr ⟨mem_antidiagonal.mpr hsum, hx, ⟨y, hy, rfl⟩⟩, ?_⟩
      rintro ⟨a, b⟩ hp
      obtain ⟨hab, ha, j, hj, rfl⟩ := mem_filter.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (a, j) ⟨ha, hj, mem_antidiagonal.mp hab⟩)
      rfl

/-- Square the generating-series identity and take the coefficient of degree `n`.
The terms on the left correct the contributions from the shared zero. -/
theorem rep_count_identity (n : ℕ) :
    sumRep digitalBasis n + 2 * ((if n ∈ C then 1 else 0) + (if n ∈ D then 1 else 0)) =
      sumRep C n + sumRep D n + 2 + (if n = 0 then 1 else 0) := by
  have h : repSeries digitalBasis * repSeries digitalBasis +
        ((repSeries C + repSeries D) + (repSeries C + repSeries D)) =
      repSeries C * repSeries C + repSeries D * repSeries D +
        (repSeries C * repSeries D + repSeries C * repSeries D) + 1 := by
    calc
      _ = (repSeries digitalBasis + 1) ^ 2 + 1 := by rw [← series_union]; ring
      _ = _ := by rw [series_union]; ring
  have hc := congrArg (PowerSeries.coeff (R := ℕ) n) h
  have hs (S : Set ℕ) : PowerSeries.coeff n (repSeries S * repSeries S) = sumRep S n :=
    (sumRep_eq_powerSeries_coeff S n).symm
  rw [two_mul (_ + _)]
  simpa only [map_add, hs, coeff_mixed, coeff_repSeries, PowerSeries.coeff_one] using hc

private theorem sum_indicator_prefix (S : Set ℕ) (N : ℕ) :
    (∑ n ∈ range N, if n ∈ S then 1 else 0) = prefixCount S N := by
  rw [← card_filter, ← Set.ncard_coe_finset, prefixCount]
  congr 1
  ext n
  simp [and_comm]

/-- The two unmixed prefix totals and the two mixed orientations count every pair,
with a correction for the common summand zero. -/
theorem sum_sumRep_digitalBasis_add_shared_zero (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ range N, sumRep digitalBasis n) + 2 * (prefixCount C N + prefixCount D N) =
      (∑ n ∈ range N, sumRep C n) + (∑ n ∈ range N, sumRep D n) + 2 * N + 1 := by
  have h := sum_congr (s₁ := range N) rfl (fun n _ => rep_count_identity n)
  simpa only [sum_add_distrib, ← mul_sum, sum_indicator_prefix, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_id, sum_ite_eq', mem_range.mpr hN, if_true, Nat.mul_comm N 2] using h

/-- Doubling a binary base-four string of length at most `k` introduces no carry. -/
private theorem double_lt_pow_four {x k : ℕ} (hx : x ∈ C) (hlt : x < 4 ^ k) : 2 * x < 4 ^ k := by
  induction k generalizing x with
  | zero => simp_all
  | succ k ih =>
    obtain ⟨hd, hdiv⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp hx
    rw [pow_succ] at hlt ⊢
    have hq := ih hdiv (by omega)
    omega

private theorem prefix_doubled_cantor (k : ℕ) : prefixCount D (4 ^ k) = 2 ^ k := by
  have hset : D ∩ Set.Iio (4 ^ k) = (fun x : ℕ => 2 * x) '' (C ∩ Set.Iio (4 ^ k)) := by
    ext n
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      change 2 * x < 4 ^ k at hlt
      exact ⟨x, ⟨hx, by change x < 4 ^ k; omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, double_lt_pow_four hx hlt⟩
  rw [prefixCount, hset, Set.ncard_image_of_injective _ (fun x y h => by
    change 2 * x = 2 * y at h
    omega)]
  exact prefixCount_radixCantor_pow_four k

private theorem sumRep_double_even (n : ℕ) : sumRep D (2 * n) = sumRep C n := by
  simp only [sumRep_def]
  refine card_bij' (fun p _ => (p.1 / 2, p.2 / 2))
    (fun p _ => (2 * p.1, 2 * p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := mem_filter.mp hp
    have hsum : 2 * x + 2 * y = 2 * n := mem_antidiagonal.mp hab
    simpa using (show (x, y) ∈ (antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ C ∧ p.2 ∈ C)
      from mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp; omega), hx, hy⟩)
  · rintro ⟨x, y⟩ hp
    obtain ⟨hab, hx, hy⟩ := mem_filter.mp hp
    have hsum : x + y = n := mem_antidiagonal.mp hab
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp; omega), ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨_, ⟨x, _, rfl⟩, ⟨y, _, rfl⟩⟩ := mem_filter.mp hp
    simp
  · rintro ⟨x, y⟩ _
    simp

private theorem sumRep_double_odd (n : ℕ) : sumRep D (2 * n + 1) = 0 := by
  rw [sumRep_def, card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hp
  obtain ⟨hab, ⟨x, _, rfl⟩, ⟨y, _, rfl⟩⟩ := mem_filter.mp hp
  have hsum : 2 * x + 2 * y = 2 * n + 1 := mem_antidiagonal.mp hab
  omega

/-- In a doubled prefix the even coefficients recover the original counts.
The odd coefficients vanish and contribute zero to every positive moment. -/
theorem sum_pow_sumRep_double_radixCantor (p N : ℕ) (hp : 0 < p) :
    (∑ n ∈ range (2 * N), sumRep D n ^ p) = ∑ n ∈ range N, sumRep C n ^ p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sumRep_double_even, sumRep_double_odd, ih,
      sum_range_succ, zero_pow hp.ne', add_zero]

/-- Only even sums contribute to the doubled Cantor prefix, one for each original sum. -/
theorem sum_sumRep_double_radixCantor_two_mul (N : ℕ) :
    (∑ n ∈ range (2 * N), sumRep D n) = ∑ n ∈ range N, sumRep C n := by
  simpa only [pow_one] using sum_pow_sumRep_double_radixCantor 1 N (by decide)

/-- Exact total of the ordered representation counts below a positive power of four. -/
theorem sum_sumRep_digitalBasis_pow_four_succ (k : ℕ) :
    (∑ n ∈ range (4 ^ (k + 1)), sumRep digitalBasis n) + 4 * 2 ^ (k + 1) = 15 * 4 ^ k + 1 := by
  have hc : (∑ n ∈ range (4 ^ (k + 1)), sumRep C n) = 4 ^ (k + 1) := by
    simpa only [pow_one] using sum_pow_sumRep_radixCantor_pow_four 1 (k + 1) (by decide)
  have hd : (∑ n ∈ range (4 ^ (k + 1)), sumRep D n) = 3 * 4 ^ k := by
    rw [show 4 ^ (k + 1) = 2 * (2 * 4 ^ k) by ring, sum_sumRep_double_radixCantor_two_mul,
      sum_sumRep_radixCantor_two_mul_pow_four]
  have h := sum_sumRep_digitalBasis_add_shared_zero (4 ^ (k + 1)) (by positivity)
  rw [hc, hd, prefixCount_radixCantor_pow_four, prefix_doubled_cantor] at h
  omega

/-- The means of the representation counts over the prefixes of length `4^k` tend to `15/4`. -/
theorem tendsto_mean_sumRep_digitalBasis_pow_four :
    Tendsto (fun k : ℕ => (∑ n ∈ range (4 ^ k), sumRep digitalBasis n : ℕ) / (4 : ℝ) ^ k)
      atTop (𝓝 (15 / 4)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 / 4 : ℝ)) (by norm_num)
  have h₄ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)
  have hlim : Tendsto (fun k : ℕ => 15 / 4 - 2 * (2 / 4 : ℝ) ^ k + (1 / 4) * (1 / 4 : ℝ) ^ k)
      atTop (𝓝 (15 / 4)) := by
    simpa only [mul_zero, sub_zero, add_zero] using
      ((tendsto_const_nhds (x := (15 / 4 : ℝ))).sub (h₂.const_mul 2)).add
      (h₄.const_mul (1 / 4))
  apply hlim.congr
  intro k
  have h : ((∑ n ∈ range (4 ^ (k + 1)), sumRep digitalBasis n : ℕ) : ℝ) + 4 * (2 : ℝ) ^ (k + 1) =
      15 * (4 : ℝ) ^ k + 1 := by exact_mod_cast sum_sumRep_digitalBasis_pow_four_succ k
  calc
    _ = (15 * (4 : ℝ) ^ k + 1 - 4 * (2 : ℝ) ^ (k + 1)) / 4 ^ (k + 1) := by
      simp only [div_pow, one_pow, pow_succ]
      field_simp
      ring
    _ = _ := by congr 1; linarith

/-- The Cantor summands alone give a lower bound at every positive order. -/
theorem pow_le_sum_pow_sumRep_digitalBasis_pow_four (p k : ℕ) (hp : 0 < p) :
    (2 + 2 ^ p) ^ k ≤ ∑ n ∈ range (4 ^ k), sumRep digitalBasis n ^ p := by
  calc
    _ = ∑ n ∈ range (4 ^ k), sumRep C n ^ p := (sum_pow_sumRep_radixCantor_pow_four p k hp).symm
    _ ≤ _ := by
      refine sum_le_sum fun n _ => Nat.pow_le_pow_left ?_ p
      simp only [sumRep_def]
      exact card_le_card (monotone_filter_right _ fun p _ hp => ⟨Or.inl hp.1, Or.inl hp.2⟩)

/-- The Cantor summands alone contribute `6^k` to the sum of squared representation counts. -/
theorem six_pow_le_sum_sumRep_digitalBasis_sq (k : ℕ) :
    6 ^ k ≤ ∑ n ∈ range (4 ^ k), sumRep digitalBasis n ^ 2 :=
  pow_le_sum_pow_sumRep_digitalBasis_pow_four 2 k (by decide)

/-- The mean square grows at least as fast as `(3/2)^k` on four-adic prefixes. -/
theorem tendsto_mean_sq_sumRep_digitalBasis_pow_four :
    Tendsto (fun k : ℕ => (∑ n ∈ range (4 ^ k), sumRep digitalBasis n ^ 2 : ℕ) / (4 : ℝ) ^ k)
      atTop atTop := by
  refine tendsto_atTop_mono (f := fun k : ℕ => (6 / 4 : ℝ) ^ k) (fun k => ?_)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast six_pow_le_sum_sumRep_digitalBasis_sq k

end ErdosSwarm.Erdos28
