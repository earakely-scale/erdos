import ErdosSwarm.Erdos5PrimePairSieve
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# A finite sieve cutoff for Erdős #5

For `X ≥ 2^100`, take the integer `R` with `R^100 ≤ X < (R+1)^100`. The upper
inequality compares the two logarithms in the sieve, while the lower one absorbs
both the error `R + R^48` and the extra unit in the inclusive prefix length `X+1`.
Under the finite sieve estimate this yields a bound uniform over every positive shift,
and the accepted window bound then gives the Erdős–Ricci positive-measure conclusion.
-/

open Filter

namespace ErdosSwarm.Erdos5

/-- The finite prime-pair estimate at sieve level `R^8`, for an inclusive prefix. -/
def FinitePrimePairSieveBound : Prop :=
  ∀ X h R : ℕ, 0 < h → 2 ≤ R →
    (primePairCount X h : ℝ) ≤ R + 8 * ((X : ℝ) + 1) * primePairWeight h /
      Real.log ((R : ℝ) + 1) ^ 2 + (R : ℝ) ^ 48

/-- Every odd-prime correction factor is at least one. -/
theorem one_le_primePairWeight (h : ℕ) : 1 ≤ primePairWeight h := by
  apply Finset.one_le_prod
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  apply (one_le_div (by linarith : 0 < (p : ℝ) - 2)).2
  linarith

/-- Room for the two sieve errors and the inclusive endpoint after clearing the logarithm. -/
private theorem cutoff_error {r L : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L) (hLr : L ≤ 100 * r) :
    80000 + (r + r ^ 48) * L ^ 2 ≤ r ^ 100 := by
  have hr₁ : 1 ≤ r := by linarith
  have hr₄₈ : r ≤ r ^ 48 := by
    simpa using pow_le_pow_right₀ hr₁ (show 1 ≤ 48 by decide)
  have hr₅₀ : 100000 ≤ r ^ 50 := calc
    (100000 : ℝ) ≤ 2 ^ 50 := by norm_num
    _ ≤ r ^ 50 := pow_le_pow_left₀ (by norm_num) hr _
  calc
    80000 + (r + r ^ 48) * L ^ 2 ≤ 80000 + (2 * r ^ 48) * (100 * r) ^ 2 := by
      apply add_le_add le_rfl
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hL hLr 2) (sq_nonneg _) (by positivity)
    _ = 80000 + 20000 * r ^ 50 := by ring
    _ ≤ 100000 * r ^ 50 := by linarith
    _ ≤ r ^ 50 * r ^ 50 := mul_le_mul_of_nonneg_right hr₅₀ (by positivity)
    _ = r ^ 100 := by ring

/-- A finite Selberg sieve bound implies the fixed-shift bound with an explicit threshold
and constant, for every positive shift. -/
theorem primePairCount_le_of_finiteSieveBound (H : FinitePrimePairSieveBound)
    {X h : ℕ} (hX : 2 ^ 100 ≤ X) (hh : 0 < h) :
    (primePairCount X h : ℝ) ≤ 80001 * primePairWeight h * X / Real.log X ^ 2 := by
  let R := Nat.nthRoot 100 X
  let L := Real.log X
  let Lr := Real.log ((R : ℝ) + 1)
  let W := primePairWeight h
  have hR : 2 ≤ R := (Nat.le_nthRoot_iff (by decide : 100 ≠ 0)).2 hX
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hlower : (R : ℝ) ^ 100 ≤ X := by
    exact_mod_cast (Nat.pow_nthRoot_le (.inl (by decide : 100 ≠ 0)) :
      Nat.nthRoot 100 X ^ 100 ≤ X)
  have hupper : (X : ℝ) < ((R : ℝ) + 1) ^ 100 := by
    exact_mod_cast Nat.lt_pow_nthRoot_add_one (by decide : 100 ≠ 0) X
  have hX₁ : (1 : ℝ) < X := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2 ^ 100) hX
  have hL : 0 < L := Real.log_pos hX₁
  have hLr : 0 < Lr := Real.log_pos (show 1 < (R : ℝ) + 1 by linarith)
  have hlog : L ≤ 100 * Lr := by
    simpa only [L, Lr, Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (zero_lt_one.trans hX₁) hupper.le
  have hlogR : Lr ≤ R := by
    dsimp [Lr]
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (R : ℝ) + 1)]
  have herr : 80000 + ((R : ℝ) + (R : ℝ) ^ 48) * L ^ 2 ≤ X :=
    (cutoff_error hR' hL.le (hlog.trans (mul_le_mul_of_nonneg_left hlogR (by norm_num)))).trans hlower
  have hratio : L ^ 2 / Lr ^ 2 ≤ 10000 := by
    apply (div_le_iff₀ (sq_pos_of_pos hLr)).2
    calc
      L ^ 2 ≤ (100 * Lr) ^ 2 := pow_le_pow_left₀ hL.le hlog 2
      _ = 10000 * Lr ^ 2 := by ring
  have hW : 1 ≤ W := one_le_primePairWeight h
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hmain : (8 * ((X : ℝ) + 1) * W / Lr ^ 2) * L ^ 2 ≤ 80000 * ((X : ℝ) + 1) * W := calc
    _ = (8 * ((X : ℝ) + 1) * W) * (L ^ 2 / Lr ^ 2) := by ring
    _ ≤ (8 * ((X : ℝ) + 1) * W) * 10000 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  calc
    (primePairCount X h : ℝ) * L ^ 2
        ≤ ((R : ℝ) + 8 * ((X : ℝ) + 1) * W / Lr ^ 2 + (R : ℝ) ^ 48) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (H X h R hh hR) (sq_nonneg _)
    _ = (8 * ((X : ℝ) + 1) * W / Lr ^ 2) * L ^ 2 + ((R : ℝ) + (R : ℝ) ^ 48) * L ^ 2 := by ring
    _ ≤ 80000 * ((X : ℝ) + 1) * W + ((R : ℝ) + (R : ℝ) ^ 48) * L ^ 2 * W :=
      add_le_add hmain (le_mul_of_one_le_right (by positivity) hW)
    _ = 80000 * W * X + (80000 + ((R : ℝ) + (R : ℝ) ^ 48) * L ^ 2) * W := by ring
    _ ≤ 80000 * W * X + (X : ℝ) * W := add_le_add le_rfl (mul_le_mul_of_nonneg_right herr hW₀)
    _ = 80001 * W * X := by ring

/-- The finite sieve estimate supplies the accepted fixed-shift hypothesis. -/
theorem primePairBound_of_finiteSieveBound (H : FinitePrimePairSieveBound) :
    PrimePairBound primePairWeight 80001 := by
  filter_upwards [eventually_ge_atTop (2 ^ 100 : ℕ)] with X hX
  exact fun h hh _ => primePairCount_le_of_finiteSieveBound H hX hh

/-- Conditional Erdős–Ricci from the finite sieve estimate and the prime-pair window bound. -/
theorem erdos_ricci_of_finiteSieveBound (H : FinitePrimePairSieveBound) :
    type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci :=
  erdos_ricci_of_primePairBound (by norm_num) (by norm_num) (by norm_num)
    windowSumBound_primePairWeight (primePairBound_of_finiteSieveBound H)

end ErdosSwarm.Erdos5
