import ErdosSwarm.Erdos28ThickenDigits
import ErdosSwarm.Erdos28DigitDensity

/-!
# The typical exponents of covering digit bases are dense in `[0, 1]`

For a radix `q ≥ 2` and an alphabet `D ⊆ range q` whose two-digit sums cover every digit,
`digitLogExponent q D` is the typical exponent of the ordered representation counts of the
digit family. Outside a set of natural density zero, `n ^ (τ - ε) < r(n) < n ^ (τ + ε)`.

Take `L = 2 ^ A` and `m = 2 ^ B` with `B ≥ 1`. Thicken `crossDigits m` by `L` in radix
`L * m ^ 2 = 2 ^ (A + 2B)`. The accepted thickening bounds then read
`(1 - 4^{-B}) A ≤ τ (A + 2B) < A + 2`. Along `A = a n` and `B = b n` this squeezes `τ` to
`a / (a + 2b)`. With `a = 2j` and `b = K - j` the limit is `j / K` for every `0 ≤ j < K`.
So every `θ ∈ [0, 1]` is a limit of attained exponents, and the closure of the set of attained
exponents is `[0, 1]`. Each fixed base keeps the density-one sandwich of its own exponent.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Filter Finset
open scoped Topology Pointwise

/-- The typical exponents of covering digit alphabets, over all radices `q ≥ 2`. -/
def coveringDigitExponents : Set ℝ :=
  {τ | ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ digitLogExponent q D = τ}

/-- The radix `2 ^ A * (2 ^ B) ^ 2` of the power-of-two thickening. -/
def powThickenRadix (A B : ℕ) : ℕ := 2 ^ A * (2 ^ B) ^ 2

/-- The alphabet `crossDigits (2 ^ B)` thickened by `2 ^ A`. -/
def powThickenDigits (A B : ℕ) : Finset ℕ := thickenDigits (2 ^ A) (crossDigits (2 ^ B))

/-- The power-of-two thickening is a covering alphabet in its radix. -/
theorem powThicken_covering (A : ℕ) {B : ℕ} (hB : 0 < B) :
    1 < powThickenRadix A B ∧ powThickenDigits A B ⊆ range (powThickenRadix A B) ∧
      ∀ r < powThickenRadix A B, ∃ a ∈ powThickenDigits A B, ∃ b ∈ powThickenDigits A B,
        a + b = r := by
  have hm : 1 < 2 ^ B := Nat.one_lt_two_pow hB.ne'
  have hm0 : 0 < 2 ^ B := by positivity
  refine ⟨?_, thickenDigits_subset (crossDigits_subset hm0),
    thickenDigits_cover (by positivity) (fun t ht => crossDigits_cover hm0 t ht)⟩
  calc
    1 < (2 ^ B) ^ 2 := one_lt_pow₀ hm (by decide)
    _ ≤ 2 ^ A * (2 ^ B) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)

/-- The thickening bounds in base-two logarithms:
`(1 - 4^{-B}) A ≤ τ (A + 2B) < A + 2`. -/
theorem powThicken_exponent_bounds (A : ℕ) {B : ℕ} (hB : 0 < B) :
    (1 - 1 / (4 : ℝ) ^ B) * A ≤
        digitLogExponent (powThickenRadix A B) (powThickenDigits A B) * (A + 2 * B) ∧
      digitLogExponent (powThickenRadix A B) (powThickenDigits A B) * (A + 2 * B) <
        A + 2 := by
  have hm : 1 < 2 ^ B := Nat.one_lt_two_pow hB.ne'
  obtain ⟨hl, hu⟩ := thickenCrossDigits_exponent_bounds (L := 2 ^ A) (by positivity) hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : ((2 ^ B : ℕ) : ℝ) ^ 2 = 4 ^ B := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hL : Real.log ((2 ^ A : ℕ) : ℝ) = A * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hQ : Real.log ((2 ^ A * (2 ^ B) ^ 2 : ℕ) : ℝ) = (A + 2 * B) * Real.log 2 := by
    rw [show 2 ^ A * (2 ^ B) ^ 2 = 2 ^ (A + 2 * B) by rw [← pow_mul, ← pow_add, mul_comm B]]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have h4L : Real.log (4 * ((2 ^ A : ℕ) : ℝ)) = (A + 2) * Real.log 2 := by
    rw [show (4 : ℝ) * ((2 ^ A : ℕ) : ℝ) = 2 ^ (A + 2) by push_cast; ring, Real.log_pow]
    push_cast
    ring
  rw [h4, hL, hQ] at hl
  rw [hQ, h4L] at hu
  change _ ≤ digitLogExponent (powThickenRadix A B) (powThickenDigits A B) * _ at hl
  change digitLogExponent (powThickenRadix A B) (powThickenDigits A B) * _ < _ at hu
  constructor
  · refine le_of_mul_le_mul_right ?_ hlog2
    calc
      _ = (1 - 1 / (4 : ℝ) ^ B) * (A * Real.log 2) := by ring
      _ ≤ _ := hl
      _ = _ := by ring
  · refine lt_of_mul_lt_mul_right ?_ hlog2.le
    calc
      _ = _ := by ring
      _ < _ := hu
      _ = _ := by ring

/-- Along `L = 2 ^ (a n)` and `m = 2 ^ (b n)` the exponent tends to `a / (a + 2b)`. -/
theorem tendsto_powThicken_exponent (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => digitLogExponent (powThickenRadix (a * n) (b * n))
      (powThickenDigits (a * n) (b * n))) atTop (𝓝 ((a : ℝ) / (a + 2 * b))) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : (0 : ℝ) < a + 2 * b := by positivity
  have hr0 : (0 : ℝ) ≤ (1 / 4) ^ b := by positivity
  have hr1 : ((1 : ℝ) / 4) ^ b < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hb.ne'
  have hlow : Tendsto (fun n : ℕ => (1 - ((1 / 4 : ℝ) ^ b) ^ n) * (a / (a + 2 * b))) atTop
      (𝓝 ((a : ℝ) / (a + 2 * b))) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_sub 1).mul_const
        ((a : ℝ) / (a + 2 * b))
  have hup : Tendsto (fun n : ℕ => (a : ℝ) / (a + 2 * b) + 2 / (a + 2 * b) / n) atTop
      (𝓝 ((a : ℝ) / (a + 2 * b))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 / ((a : ℝ) + 2 * b)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨h1, -⟩ := powThicken_exponent_bounds (a * n) (Nat.mul_pos hb hn)
    rw [pow_mul, ← one_div_pow, ← one_div_pow] at h1
    push_cast at h1
    rw [mul_div_assoc', div_le_iff₀ hc]
    refine le_of_mul_le_mul_right ?_ hn'
    calc
      _ = (1 - ((1 / 4 : ℝ) ^ b) ^ n) * (a * n) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨-, h2⟩ := powThicken_exponent_bounds (a * n) (Nat.mul_pos hb hn)
    push_cast at h2
    rw [div_div, div_add_div _ _ hc.ne' (by positivity), le_div_iff₀ (by positivity)]
    nlinarith

/-- Every `θ ∈ [0, 1]` is approximated by the exponent of some covering digit alphabet. -/
theorem exists_digitLogExponent_near {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
      (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - θ| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hθk : 0 ≤ θ * k := mul_nonneg hθ.1 (Nat.cast_nonneg k)
  have hjle : (⌊θ * k⌋₊ : ℝ) ≤ θ * k := Nat.floor_le hθk
  have hjgt : θ * k < ⌊θ * k⌋₊ + 1 := Nat.lt_floor_add_one _
  have hjk : ⌊θ * k⌋₊ ≤ k := by
    have : (⌊θ * k⌋₊ : ℝ) ≤ k :=
      hjle.trans (by nlinarith [hθ.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    exact_mod_cast this
  set j := ⌊θ * k⌋₊ with hj
  have hb : 0 < k + 1 - j := by omega
  have hK : (0 : ℝ) < k + 1 := by positivity
  have hlim := tendsto_powThicken_exponent (2 * j) hb
  have hval : ((2 * j : ℕ) : ℝ) / ((2 * j : ℕ) + 2 * ((k + 1 - j : ℕ) : ℝ)) = j / (k + 1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rw [hval] at hlim
  have hk' : 4 < ε * (k + 1) := by
    have := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hnear : |(j : ℝ) / (k + 1) - θ| < ε / 2 := by
    have e : (j : ℝ) / (k + 1) - θ = (j - θ * k - θ) / (k + 1) := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hK, div_lt_iff₀ hK, abs_lt]
    constructor <;> nlinarith [hθ.1, hθ.2]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  have hdist := hN (N + 1) (Nat.le_succ N)
  rw [Real.dist_eq] at hdist
  obtain ⟨hq, hD, hc⟩ := powThicken_covering (2 * j * (N + 1)) (Nat.mul_pos hb (by omega : 0 < N + 1))
  refine ⟨_, _, hq, hD, hc, ?_⟩
  calc
    _ = |(digitLogExponent (powThickenRadix (2 * j * (N + 1)) ((k + 1 - j) * (N + 1)))
            (powThickenDigits (2 * j * (N + 1)) ((k + 1 - j) * (N + 1))) - j / (k + 1)) +
          ((j : ℝ) / (k + 1) - θ)| := by rw [sub_add_sub_cancel]
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist hnear
    _ = ε := by ring

/-- **The attained exponents are dense in `[0, 1]`.** The closure of the set of typical
exponents of covering digit alphabets is the unit interval. -/
theorem closure_coveringDigitExponents : closure coveringDigitExponents = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro _ ⟨q, D, hq, -, -, rfl⟩
    exact digitLogExponent_mem_Icc D hq
  · intro θ hθ
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨q, D, hq, hD, hc, h⟩ := exists_digitLogExponent_near hθ hε
    exact ⟨_, ⟨q, D, hq, hD, hc, rfl⟩, by rwa [Real.dist_eq, abs_sub_comm]⟩

private theorem hasDensity_zero_of_subset_union {S A B : Set ℕ} (h : S ⊆ A ∪ B)
    (hA : A.HasDensity 0) (hB : B.HasDensity 0) : S.HasDensity 0 := by
  have hAB : Tendsto (fun N => A.partialDensity Set.univ N + B.partialDensity Set.univ N)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hB
  refine tendsto_const_nhds.squeeze hAB (fun _ => by positivity) fun N => ?_
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  calc
    _ ≤ ((A ∪ B) ∩ Set.Iio N).ncard := Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
      ((Set.finite_Iio N).inter_of_right _)
    _ ≤ _ := by
      rw [Set.union_inter_distrib_right]
      exact Set.ncard_union_le _ _

private theorem hasDensity_one_of_compl {S : Set ℕ} (h : Sᶜ.HasDensity 0) :
    S.HasDensity 1 := by
  have h' := Set.HasDensity.univ_nat_hasDensity_one.sub h
  rw [sub_zero] at h'
  apply h'.congr
  intro N
  apply sub_eq_iff_eq_add.mpr
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio,
    ← add_div, ← Nat.cast_add]
  congr 2
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iio N) S (Set.finite_Iio N)
  simpa only [Set.sdiff_eq, Set.inter_comm (Set.Iio N), Nat.ncard_Iio] using hpart.symm

/-- **Density-one sandwich at any prescribed exponent.** For `θ ∈ [0, 1]` and `ε > 0` some
covering digit alphabet has exponent within `ε` of `θ`. Its digit family is an additive basis
of order two, and `n ^ (θ - ε) < r(n) < n ^ (θ + ε)` on a set of natural density one. -/
theorem exists_digitFamily_sumRep_sandwich {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
      (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - θ| < ε ∧
      digitFamily q D + digitFamily q D = Set.univ ∧
      {n : ℕ | (n : ℝ) ^ (θ - ε) < sumRep (digitFamily q D) n ∧
        (sumRep (digitFamily q D) n : ℝ) < (n : ℝ) ^ (θ + ε)}.HasDensity 1 := by
  obtain ⟨q, D, hq, hD, hc, hτ⟩ := exists_digitLogExponent_near hθ hε
  refine ⟨q, D, hq, hD, hc, hτ, digitFamily_add_self hq hc, ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.mp hτ
  have hα : max (θ - ε) 0 < digitLogExponent q D :=
    max_lt (by linarith) (digitLogExponent_pos hq hD hc)
  have hL := hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent hq hD hc
    (le_max_right _ _) hα
  have hU := hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt hq hD hc
    (by linarith : digitLogExponent q D < θ + ε)
  apply hasDensity_one_of_compl
  refine hasDensity_zero_of_subset_union ?_ (hasDensity_zero_of_subset_union subset_rfl hL hU)
    (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0))
  intro n hn
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Or.inr rfl
  · refine Or.inl ?_
    rcases hn with h | h
    · exact Or.inl (h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0)
        (le_max_left _ _)))
    · exact Or.inr h

end ErdosSwarm.Erdos28Windows
