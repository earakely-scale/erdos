import ErdosSwarm.Erdos28DigitEnergy
import ErdosSwarm.Erdos28BaseFiveSecondMoment
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The second-moment exponent of a radix digit family, at every cutoff

Let `q ≥ 2` and `0 ∈ D ⊆ range q`, and let `R(n)` count the ordered representations of `n`
as a sum of two elements of the digit family with digits in `D`. Put
`M(X) = ∑_{n < X} R(n)²`.

The block energy `E` and overlap `H` obey the transfer of `Erdos28DigitEnergy`:
`E' = a E + b H`, `H' = c E + d H` with `E₀ = 1`, `H₀ = 0` and `2H ≤ E`, where
`a = C(0)`, `b = 2C(1)`, `c = C(q)` and `d = C(q-1) + C(q+1)`. Define
`λ = a` if `b c = 0`, and `λ = (a + d + √((a - d)² + 4bc)) / 2` otherwise.

* If `b c = 0`, then `E_k = a^k` exactly.
* Otherwise `(1, w)` with `w = (λ - a)/c ≥ 0` is a left eigenvector, so
  `E_k + w H_k = λ^k`.

In both cases `E_k ≤ λ^k ≤ (1 + w/2) E_k`. Comparing `E_k` with the moments at the adjacent
powers `q^k` and `q^(k+1)` gives `M(X) ≍ λ^⌊log_q X⌋` uniformly in `X > 0`. It follows that
`log M(X) / log X → log λ / log q`. No covering hypothesis on `D` is needed. For `q = 5`,
`D = {0, 1, 3}` the root is `(19 + √281)/2`, matching `Erdos28BaseFiveSecondMoment`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Topology

-- ## The root of an abstract two-state transfer

/-- The growth root of the nonnegative transfer matrix `((a, b), (c, d))` started at `(1, 0)`.
It is `a` when `b c = 0`, and the Perron root otherwise. -/
noncomputable def transferRoot (a b c d : ℕ) : ℝ :=
  if b * c = 0 then (a : ℝ) else ((a : ℝ) + d + Real.sqrt (((a : ℝ) - d) ^ 2 + 4 * b * c)) / 2

/-- The left-eigenvector weight `(λ - a) / c`. It is zero when `b c = 0`. -/
noncomputable def transferWeight (a b c d : ℕ) : ℝ :=
  (transferRoot a b c d - a) / c

theorem le_transferRoot (a b c d : ℕ) : (a : ℝ) ≤ transferRoot a b c d := by
  unfold transferRoot
  split_ifs with h
  · exact le_rfl
  · have hs : |(a : ℝ) - d| ≤ Real.sqrt (((a : ℝ) - d) ^ 2 + 4 * b * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    linarith [le_abs_self ((a : ℝ) - d)]

theorem transferWeight_nonneg (a b c d : ℕ) : 0 ≤ transferWeight a b c d :=
  div_nonneg (sub_nonneg.mpr (le_transferRoot a b c d)) (Nat.cast_nonneg c)

/-- The explicit root when `b c ≠ 0`, for any nonnegative square root of the discriminant. -/
theorem transferRoot_of_ne {a b c d : ℕ} (hbc : b * c ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (hs2 : s ^ 2 = ((a : ℝ) - d) ^ 2 + 4 * b * c) :
    transferRoot a b c d = ((a : ℝ) + d + s) / 2 := by
  rw [transferRoot, if_neg hbc, ← hs2, Real.sqrt_sq hs]

theorem transferRoot_of_eq {a b c d : ℕ} (hbc : b * c = 0) : transferRoot a b c d = a := by
  rw [transferRoot, if_pos hbc]

private theorem transferRoot_quadratic {a b c d : ℕ} (hbc : b * c ≠ 0) :
    transferRoot a b c d ^ 2 =
      ((a : ℝ) + d) * transferRoot a b c d - ((a : ℝ) * d - (b : ℝ) * c) := by
  set s := Real.sqrt (((a : ℝ) - d) ^ 2 + 4 * b * c) with hsdef
  have hs2 : s ^ 2 = ((a : ℝ) - d) ^ 2 + 4 * b * c := Real.sq_sqrt (by positivity)
  rw [transferRoot_of_ne hbc (Real.sqrt_nonneg _) hs2]
  linear_combination (1 / 4 : ℝ) * hs2

/-- In the transfer `E' = a E + b H`, `H' = c E + d H` from `(1, 0)`, the weighted sum
`E + w H` is exactly `λ^k`. -/
theorem transfer_weighted_eq_pow {a b c d : ℕ} {E H : ℕ → ℕ} (hE0 : E 0 = 1) (hH0 : H 0 = 0)
    (hE : ∀ k, E (k + 1) = a * E k + b * H k) (hH : ∀ k, H (k + 1) = c * E k + d * H k)
    (k : ℕ) :
    (E k : ℝ) + transferWeight a b c d * H k = transferRoot a b c d ^ k := by
  by_cases hbc : b * c = 0
  · have hw : transferWeight a b c d = 0 := by
      rw [transferWeight, transferRoot_of_eq hbc, sub_self, zero_div]
    rw [hw, zero_mul, add_zero, transferRoot_of_eq hbc]
    have hEk : ∀ k, E k = a ^ k := by
      rcases Nat.mul_eq_zero.mp hbc with hb | hc
      · intro k
        induction k with
        | zero => simp [hE0]
        | succ k ih => rw [hE, ih, hb, zero_mul, add_zero, pow_succ, mul_comm]
      · have hHk : ∀ k, H k = 0 := by
          intro k
          induction k with
          | zero => exact hH0
          | succ k ih => rw [hH, ih, hc]; ring
        intro k
        induction k with
        | zero => simp [hE0]
        | succ k ih => rw [hE, ih, hHk, mul_zero, add_zero, pow_succ, mul_comm]
    exact_mod_cast hEk k
  · have hc : (c : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_ne_zero_iff.mp hbc).2
    have hq := transferRoot_quadratic (a := a) (b := b) (c := c) (d := d) hbc
    set r := transferRoot a b c d
    have hw : transferWeight a b c d = (r - a) / c := rfl
    have step (x y : ℝ) : ((a : ℝ) * x + b * y) + (r - a) / c * ((c : ℝ) * x + d * y) =
        r * (x + (r - a) / c * y) := by
      field_simp
      linear_combination (-y) * hq
    induction k with
    | zero => simp [hE0, hH0]
    | succ k ih =>
      rw [hE, hH, pow_succ', ← ih, hw]
      push_cast
      exact step _ _

/-- The energy is comparable to `λ^k`: `E_k ≤ λ^k ≤ (1 + w/2) E_k`. -/
theorem transfer_pow_bounds {a b c d : ℕ} {E H : ℕ → ℕ} (hE0 : E 0 = 1) (hH0 : H 0 = 0)
    (hE : ∀ k, E (k + 1) = a * E k + b * H k) (hH : ∀ k, H (k + 1) = c * E k + d * H k)
    (h2 : ∀ k, 2 * H k ≤ E k) (k : ℕ) :
    (E k : ℝ) ≤ transferRoot a b c d ^ k ∧
      transferRoot a b c d ^ k ≤ (1 + transferWeight a b c d / 2) * E k := by
  have heq := transfer_weighted_eq_pow hE0 hH0 hE hH k
  have hw := transferWeight_nonneg a b c d
  have hHk : (0 : ℝ) ≤ H k := Nat.cast_nonneg _
  have h2k : (2 : ℝ) * H k ≤ E k := by exact_mod_cast h2 k
  constructor
  · rw [← heq]
    exact le_add_of_nonneg_right (mul_nonneg hw hHk)
  · rw [← heq]
    nlinarith [mul_le_mul_of_nonneg_left h2k hw]

-- ## The digit transfer

/-- The Perron root `λ` of the digit-energy transfer of the alphabet `D` in radix `q`. -/
noncomputable def digitMomentRoot (q : ℕ) (D : Finset ℕ) : ℝ :=
  transferRoot (digitSumCorrelation q D 0) (2 * digitSumCorrelation q D 1)
    (digitSumCorrelation q D q)
    (digitSumCorrelation q D (q - 1) + digitSumCorrelation q D (q + 1))

/-- The weight `w = (λ - a)/c` of the digit-energy transfer. -/
noncomputable def digitMomentWeight (q : ℕ) (D : Finset ℕ) : ℝ :=
  transferWeight (digitSumCorrelation q D 0) (2 * digitSumCorrelation q D 1)
    (digitSumCorrelation q D q)
    (digitSumCorrelation q D (q - 1) + digitSumCorrelation q D (q + 1))

/-- Sum of the squared ordered representation counts of the digit family below `X`. -/
noncomputable def digitSecondMoment (q : ℕ) (D : Finset ℕ) (X : ℕ) : ℕ :=
  ∑ n ∈ range X, sumRep (digitFamily q D) n ^ 2

theorem digitMomentWeight_nonneg (q : ℕ) (D : Finset ℕ) : 0 ≤ digitMomentWeight q D :=
  transferWeight_nonneg _ _ _ _

/-- `E_k + w H_k = λ^k` for the digit blocks. -/
theorem digitBlockEnergy_weighted_eq_pow {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q)
    (hD : D ⊆ range q) (k : ℕ) :
    (digitBlockEnergy q D k : ℝ) + digitMomentWeight q D * digitBlockOverlap q D k =
      digitMomentRoot q D ^ k :=
  transfer_weighted_eq_pow (digitBlockEnergy_zero q D) (digitBlockOverlap_zero q D)
    (digitBlockEnergy_succ hq hD) (digitBlockOverlap_succ hq hD) k

/-- `E_k ≤ λ^k ≤ (1 + w/2) E_k` for the digit blocks. -/
theorem digitBlockEnergy_pow_bounds {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q)
    (hD : D ⊆ range q) (k : ℕ) :
    (digitBlockEnergy q D k : ℝ) ≤ digitMomentRoot q D ^ k ∧
      digitMomentRoot q D ^ k ≤ (1 + digitMomentWeight q D / 2) * digitBlockEnergy q D k :=
  transfer_pow_bounds (digitBlockEnergy_zero q D) (digitBlockOverlap_zero q D)
    (digitBlockEnergy_succ hq hD) (digitBlockOverlap_succ hq hD)
    (two_mul_digitBlockOverlap_le hD) k

private theorem cnt_zero_of_mem {D : Finset ℕ} (h0 : 0 ∈ D) : cnt D 0 = 1 := by
  rw [cnt, card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp only [mem_filter, mem_singleton, nonpos_iff_eq_zero]
  constructor
  · exact fun h => h.2.1
  · rintro rfl
    exact ⟨h0, rfl, h0⟩

/-- `a = C(0) ≥ 1` when `0 ∈ D`. -/
theorem one_le_digitSumCorrelation_zero {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) :
    1 ≤ digitSumCorrelation q D 0 := by
  rw [digitSumCorrelation]
  calc 1 = cnt D 0 * cnt D (0 + 0) := by rw [cnt_zero_of_mem h0]
    _ ≤ _ := single_le_sum (f := fun t => cnt D t * cnt D (t + 0)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 0 < q + q))

theorem one_le_digitMomentRoot {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) :
    1 ≤ digitMomentRoot q D := by
  have h := le_transferRoot (digitSumCorrelation q D 0) (2 * digitSumCorrelation q D 1)
    (digitSumCorrelation q D q)
    (digitSumCorrelation q D (q - 1) + digitSumCorrelation q D (q + 1))
  have ha : (1 : ℝ) ≤ digitSumCorrelation q D 0 := by
    exact_mod_cast one_le_digitSumCorrelation_zero hq h0
  exact ha.trans h

theorem digitMomentRoot_pos {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) :
    0 < digitMomentRoot q D :=
  lt_of_lt_of_le one_pos (one_le_digitMomentRoot hq h0)

-- ## Prefix comparisons

/-- The moment at `q^k` is at most `E_k`, and `E_k` is at most the moment at `q^(k+1)`. -/
theorem digitSecondMoment_energy_bounds {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D)
    (hD : D ⊆ range q) (k : ℕ) :
    digitSecondMoment q D (q ^ k) ≤ digitBlockEnergy q D k ∧
      digitBlockEnergy q D k ≤ digitSecondMoment q D (q ^ (k + 1)) := by
  let B := digitBlock q D k
  have hs : B ⊆ range (q ^ k) := digitBlock_subset_range hD k
  have hB : (B : Set ℕ) ⊆ digitFamily q D :=
    Set.subset_iUnion (fun j => (digitBlock q D j : Set ℕ)) k
  have hE : digitBlockEnergy q D k = ∑ n ∈ range (q ^ k + q ^ k), sumRep (B : Set ℕ) n ^ 2 :=
    addEnergy_self_eq_sum_range_sumRep_sq hs
  rw [hE]
  constructor
  · calc
      digitSecondMoment q D (q ^ k) = ∑ n ∈ range (q ^ k), sumRep (B : Set ℕ) n ^ 2 := by
        exact sum_congr rfl fun n hn => congrArg (· ^ 2)
          (sumRep_digitFamily_eq_block_of_lt (by omega) h0 (mem_range.mp hn))
      _ ≤ _ := sum_le_sum_of_subset (range_mono (Nat.le_add_right _ _))
  · calc
      _ ≤ ∑ n ∈ range (q ^ k + q ^ k), sumRep (digitFamily q D) n ^ 2 :=
        sum_le_sum fun n _ => Nat.pow_le_pow_left (sumRep_mono_set hB n) 2
      _ ≤ digitSecondMoment q D (q ^ (k + 1)) := by
        apply sum_le_sum_of_subset
        apply range_mono
        rw [pow_succ]
        nlinarith [Nat.one_le_pow k q (by omega)]

private theorem digitSecondMoment_one {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) :
    digitSecondMoment q D 1 = 1 := by
  have hz : sumRep (digitFamily q D) 0 = 1 := by
    rw [sumRep_digitFamily_eq_block_of_lt (k := 0) (by omega) h0 (by simp), ← cnt_eq_sumRep]
    rfl
  rw [digitSecondMoment, sum_range_one, hz, one_pow]

-- ## Bounds at every cutoff and the exponent

/-- For every positive cutoff, `M(X)` lies between `λ^⌊log_q X⌋ / (λ (1 + w/2))` and
`λ · λ^⌊log_q X⌋`. -/
theorem digitSecondMoment_bounds_explicit {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D)
    (hD : D ⊆ range q) (X : ℕ) (hX : 0 < X) :
    (1 / (digitMomentRoot q D * (1 + digitMomentWeight q D / 2))) *
        digitMomentRoot q D ^ Nat.log q X ≤ digitSecondMoment q D X ∧
      (digitSecondMoment q D X : ℝ) ≤ digitMomentRoot q D * digitMomentRoot q D ^ Nat.log q X := by
  set r := digitMomentRoot q D
  set w := digitMomentWeight q D
  have hr1 : 1 ≤ r := one_le_digitMomentRoot hq h0
  have hr : 0 < r := lt_of_lt_of_le one_pos hr1
  have hw : 0 ≤ w := digitMomentWeight_nonneg q D
  have hK : 0 < r * (1 + w / 2) := by positivity
  set k := Nat.log q X with hkdef
  have mono : Monotone (digitSecondMoment q D) :=
    fun _ _ h => sum_le_sum_of_subset (range_mono h)
  have hlo : digitSecondMoment q D (q ^ k) ≤ digitSecondMoment q D X :=
    mono (Nat.pow_log_le_self q hX.ne')
  have hhi : digitSecondMoment q D X ≤ digitSecondMoment q D (q ^ (k + 1)) :=
    mono (Nat.lt_pow_succ_log_self (by omega : 1 < q) X).le
  constructor
  · refine le_trans ?_ (by exact_mod_cast hlo : (digitSecondMoment q D (q ^ k) : ℝ) ≤ _)
    rw [one_div_mul_eq_div, div_le_iff₀ hK]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero, pow_zero, digitSecondMoment_one hq h0, Nat.cast_one, one_mul]
      nlinarith
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj]
      have hE := (digitSecondMoment_energy_bounds hq h0 hD j).2
      have hb := (digitBlockEnergy_pow_bounds hq hD j).2
      have hEc : (digitBlockEnergy q D j : ℝ) ≤ digitSecondMoment q D (q ^ (j + 1)) := by
        exact_mod_cast hE
      have hrj : 0 ≤ r ^ j := by positivity
      calc r ^ (j + 1) = r * r ^ j := by ring
        _ ≤ r * ((1 + w / 2) * digitBlockEnergy q D j) := mul_le_mul_of_nonneg_left hb hr.le
        _ ≤ r * ((1 + w / 2) * digitSecondMoment q D (q ^ (j + 1))) := by
          apply mul_le_mul_of_nonneg_left _ hr.le
          exact mul_le_mul_of_nonneg_left hEc (by positivity)
        _ = (digitSecondMoment q D (q ^ (j + 1)) : ℝ) * (r * (1 + w / 2)) := by ring
  · calc
      (digitSecondMoment q D X : ℝ) ≤ digitBlockEnergy q D (k + 1) := by
        exact_mod_cast hhi.trans (digitSecondMoment_energy_bounds hq h0 hD (k + 1)).1
      _ ≤ r ^ (k + 1) := (digitBlockEnergy_pow_bounds hq hD _).1
      _ = r * r ^ k := by ring

/-- Uniform two-sided bounds: positive constants `c₁, c₂`, independent of `X`, with
`c₁ λ^⌊log_q X⌋ ≤ M(X) ≤ c₂ λ^⌊log_q X⌋` for every `X > 0`. -/
theorem digitSecondMoment_bounds {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D)
    (hD : D ⊆ range q) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ X : ℕ, 0 < X →
      c₁ * digitMomentRoot q D ^ Nat.log q X ≤ digitSecondMoment q D X ∧
        (digitSecondMoment q D X : ℝ) ≤ c₂ * digitMomentRoot q D ^ Nat.log q X := by
  have hr := digitMomentRoot_pos hq h0
  have hw := digitMomentWeight_nonneg q D
  exact ⟨_, by positivity, _, hr, fun X hX => digitSecondMoment_bounds_explicit hq h0 hD X hX⟩

private theorem tendsto_log_scaled_pow {q : ℕ} (hq : 2 ≤ q) {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) :
    Tendsto (fun X : ℕ => Real.log (c * r ^ Nat.log q X) / Real.log X) atTop
      (𝓝 (Real.log r / Real.log q)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun X : ℕ => Real.logb q X) atTop atTop :=
    (Real.tendsto_logb_atTop hq1).comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun X : ℕ => (Nat.log q X : ℝ) / Real.logb q X) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.natFloor_logb_natCast] using
      tendsto_nat_floor_div_atTop.comp hbase
  have hlim := (hlog.const_div_atTop (Real.log c)).add (hfloor.mul_const (Real.log r / Real.log q))
  rw [one_mul, zero_add] at hlim
  refine hlim.congr fun X => ?_
  rw [Real.log_mul hc.ne' (pow_pos hr _).ne', Real.log_pow, add_div]
  rw [Real.logb, div_div_eq_mul_div]
  field_simp [(Real.log_pos hq1).ne']

/-- The logarithmic growth exponent of the second moment along all natural cutoffs:
`log M(X) / log X → log λ / log q`. -/
theorem tendsto_log_digitSecondMoment_div_log {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q)
    (h0 : 0 ∈ D) (hD : D ⊆ range q) :
    Tendsto (fun X : ℕ => Real.log (digitSecondMoment q D X) / Real.log X) atTop
      (𝓝 (Real.log (digitMomentRoot q D) / Real.log q)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hb⟩ := digitSecondMoment_bounds hq h0 hD
  have hr := digitMomentRoot_pos hq h0
  have hev : ∀ᶠ X : ℕ in atTop,
      Real.log (c₁ * digitMomentRoot q D ^ Nat.log q X) / Real.log X ≤
        Real.log (digitSecondMoment q D X) / Real.log X ∧
      Real.log (digitSecondMoment q D X) / Real.log X ≤
        Real.log (c₂ * digitMomentRoot q D ^ Nat.log q X) / Real.log X := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
    obtain ⟨hl, hu⟩ := hb X (by omega)
    have hpos := mul_pos hc₁ (pow_pos hr (Nat.log q X))
    have hden := (Real.log_pos (Nat.one_lt_cast.mpr hX)).le
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hpos hl) hden,
      div_le_div_of_nonneg_right (Real.log_le_log (hpos.trans_le hl) hu) hden⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_log_scaled_pow hq hr hc₁) (tendsto_log_scaled_pow hq hr hc₂)
    (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)

-- ## Base five with digits `{0, 1, 3}`

/-- For `q = 5`, `D = {0, 1, 3}` the transfer is `((15, 20), (2, 4))` and
`λ = (19 + √281)/2`. -/
theorem digitMomentRoot_baseFive :
    digitMomentRoot 5 {0, 1, 3} = (19 + Real.sqrt 281) / 2 := by
  have h : (digitSumCorrelation 5 {0, 1, 3} 0, 2 * digitSumCorrelation 5 {0, 1, 3} 1,
      digitSumCorrelation 5 {0, 1, 3} 5,
      digitSumCorrelation 5 {0, 1, 3} (5 - 1) + digitSumCorrelation 5 {0, 1, 3} (5 + 1)) =
      (15, 20, 2, 4) := by decide
  simp only [Prod.mk.injEq] at h
  rw [digitMomentRoot, h.1, h.2.1, h.2.2.1, h.2.2.2,
    transferRoot_of_ne (by norm_num) (Real.sqrt_nonneg 281)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)]
  push_cast
  ring

/-- The general moment specializes to the base-five moment. -/
theorem digitSecondMoment_baseFive :
    digitSecondMoment 5 {0, 1, 3} = baseFiveSecondMoment := rfl

end ErdosSwarm.Erdos28Windows
