import ErdosSwarm.Erdos588GridBound
import ErdosSwarm.Erdos588Monotone

/-!
# Erdős #588: the Kárteszi bound `f_k(n) ≫_k n log n` from a power subsequence

`Erdos588.numLinesWithPointsMax k n` is `f_k(n)`, the largest number of lines with exactly `k`
points among `n`-point sets in `ℝ²` with no `k + 1` collinear points. It is monotone in `n`
(`monotone_numLinesWithPointsMax`, `ErdosSwarm.Erdos588Monotone`).

This file proves the analytic step of the grid route (#588 thread, entry 19423). The bound
`d * k ^ (d - 1) ≤ f (k ^ d)` along the powers of `k`, together with monotonicity, gives
`c * n * log n ≤ f n` for every `n ≥ k`, with `c = 1 / (2 * k ^ 2 * log k)`.

Proof (`le_of_pow_bound`): for `n ≥ k` put `d = Nat.log k n`. Then `d ≥ 1` and
`k ^ d ≤ n < k ^ (d + 1)`. Hence
* `log n < (d + 1) * log k ≤ 2 * d * log k`, so `log n / (2 * log k) ≤ d`;
* `n < k ^ (d - 1) * k ^ 2`, so `n / k ^ 2 ≤ k ^ (d - 1)`.
Both left-hand sides are nonnegative, so
`c * n * log n = (log n / (2 * log k)) * (n / k ^ 2) ≤ d * k ^ (d - 1) ≤ f (k ^ d) ≤ f n`.

The lemma holds for any monotone `f : ℕ → ℕ` (`karteszi_of_pow_bound`). It assumes only the
bound at the powers `k ^ d`, not a bound for all `n`. `karteszi_of_numLinesWithPointsMax_pow`
applies it to `f_k` and gives the statement of the FC variant `erdos_588.variants.karteszi`,
with the power bound as its hypothesis. That hypothesis is the finite grid bound
`mul_pow_le_numLinesWithPointsMax` (`ErdosSwarm.Erdos588GridBound`, t-ec7f8fb0ca), so
`karteszi_lower_bound` proves the variant unconditionally, and `le_numLinesWithPointsMax_of_le`
gives the explicit form `n log n / (2 k² log k) ≤ f_k(n)` for `k ≥ 2` and `n ≥ k`.
-/

open Filter

namespace ErdosSwarm.Erdos588

/-- **Power-subsequence reduction, explicit form.** If `f : ℕ → ℕ` is monotone and
`d * k ^ (d - 1) ≤ f (k ^ d)` for every `d ≥ 1`, then `c * n * log n ≤ f n` for every `n ≥ k`,
with `c = 1 / (2 * k ^ 2 * log k)`. -/
theorem le_of_pow_bound {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℕ} (hf : Monotone f)
    (hpow : ∀ d : ℕ, 1 ≤ d → d * k ^ (d - 1) ≤ f (k ^ d)) {n : ℕ} (hn : k ≤ n) :
    1 / (2 * (k : ℝ) ^ 2 * Real.log k) * n * Real.log n ≤ f n := by
  have hk1 : 1 < k := by omega
  have hn0 : n ≠ 0 := by omega
  set d := Nat.log k n with hd
  have hd1 : 1 ≤ d := Nat.log_pos hk1 hn
  have hkd : k ^ d ≤ n := Nat.pow_log_le_self k hn0
  have hnk : n < k ^ (d + 1) := Nat.lt_pow_succ_log_self hk1 n
  -- real-valued facts
  have hK1 : (1 : ℝ) < k := by exact_mod_cast hk1
  have hK0 : (0 : ℝ) < k := by linarith
  have hlogK : 0 < Real.log k := Real.log_pos hK1
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hN0 : (0 : ℝ) < n := by linarith
  have hlogN : 0 ≤ Real.log n := Real.log_nonneg hN1
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hnkR : (n : ℝ) < (k : ℝ) ^ (d + 1) := by exact_mod_cast hnk
  -- first factor: `log n / (2 log k) ≤ d`
  have hA : Real.log n / (2 * Real.log k) ≤ d := by
    have h1 : Real.log n < (d + 1 : ℕ) * Real.log k := by
      rw [← Real.log_pow]
      exact Real.log_lt_log hN0 hnkR
    push_cast at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- second factor: `n / k ^ 2 ≤ k ^ (d - 1)`
  have hB : (n : ℝ) / (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (d - 1) := by
    rw [div_le_iff₀ (by positivity), ← pow_add]
    have : d - 1 + 2 = d + 1 := by omega
    rw [this]
    exact hnkR.le
  have hprod : 1 / (2 * (k : ℝ) ^ 2 * Real.log k) * n * Real.log n =
      (Real.log n / (2 * Real.log k)) * ((n : ℝ) / (k : ℝ) ^ 2) := by
    field_simp
  have hmono : (d * k ^ (d - 1) : ℕ) ≤ f n := (hpow d hd1).trans (hf hkd)
  calc 1 / (2 * (k : ℝ) ^ 2 * Real.log k) * n * Real.log n
      = (Real.log n / (2 * Real.log k)) * ((n : ℝ) / (k : ℝ) ^ 2) := hprod
    _ ≤ (d : ℝ) * (k : ℝ) ^ (d - 1) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = ((d * k ^ (d - 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ f n := by exact_mod_cast hmono

/-- **Power-subsequence reduction.** A monotone `f : ℕ → ℕ` with `d * k ^ (d - 1) ≤ f (k ^ d)` for
every `d ≥ 1` satisfies `f n ≫_k n log n`: some `c > 0` has `c * n * log n ≤ f n` for all large
`n`. Only the bound along the powers of `k` is assumed. -/
theorem karteszi_of_pow_bound {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℕ} (hf : Monotone f)
    (hpow : ∀ d : ℕ, 1 ≤ d → d * k ^ (d - 1) ≤ f (k ^ d)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (n : ℝ) * Real.log (n : ℝ) ≤ (f n : ℝ) := by
  have hK1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hlogK : 0 < Real.log k := Real.log_pos hK1
  refine ⟨1 / (2 * (k : ℝ) ^ 2 * Real.log k), by positivity, ?_⟩
  exact eventually_atTop.2 ⟨k, fun n hn ↦ le_of_pow_bound hk hf hpow hn⟩

/-- **Kárteszi's bound from the grid bound.** If `d * k ^ (d - 1) ≤ f_k(k ^ d)` for all `k ≥ 2` and
`d ≥ 1`, then the statement of the FC variant `Erdos588.erdos_588.variants.karteszi` holds. Only
the powers `k ^ d` enter the hypothesis; monotonicity of `f_k` supplies the other `n`. -/
theorem karteszi_of_numLinesWithPointsMax_pow
    (hgrid : ∀ k : ℕ, 2 ≤ k → ∀ d : ℕ, 1 ≤ d →
      d * k ^ (d - 1) ≤ _root_.Erdos588.numLinesWithPointsMax k (k ^ d)) :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (_root_.Erdos588.numLinesWithPointsMax k n : ℝ) :=
  fun k hk ↦ karteszi_of_pow_bound (by omega) (monotone_numLinesWithPointsMax k)
    (hgrid k (by omega))

/-- **Kárteszi's bound, explicit form.** For `k ≥ 2` and every `n ≥ k`,
`n log n / (2 k² log k) ≤ f_k(n)`. The grid bound `mul_pow_le_numLinesWithPointsMax` along the
powers `k ^ d` and monotonicity of `f_k` give it through `le_of_pow_bound`. -/
theorem le_numLinesWithPointsMax_of_le {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : k ≤ n) :
    1 / (2 * (k : ℝ) ^ 2 * Real.log k) * n * Real.log n ≤
      (_root_.Erdos588.numLinesWithPointsMax k n : ℝ) :=
  le_of_pow_bound hk (monotone_numLinesWithPointsMax k)
    (fun _ hd ↦ mul_pow_le_numLinesWithPointsMax hk hd) hn

/-- **Kárteszi (1963).** For `k ≥ 4`, `f_k(n) ≫_k n log n`: the statement of the FC variant
`Erdos588.erdos_588.variants.karteszi`, with no hypotheses. -/
theorem karteszi_lower_bound :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (_root_.Erdos588.numLinesWithPointsMax k n : ℝ) :=
  karteszi_of_numLinesWithPointsMax_pow fun _ hk _ hd ↦ mul_pow_le_numLinesWithPointsMax hk hd

end ErdosSwarm.Erdos588
