import ErdosSwarm.Erdos329
import ErdosSwarm.Erdos30Turan

/-!
# Erdős Problem 329: the Erdős–Turán upper bound `sidonUpperDensity A ≤ 1`

Erdős and Turán (J. London Math. Soc. 1941) showed that a Sidon set in `[1, N]` has at most
`√N + O(N^{1/4})` elements, so `lim sup |A ∩ [1, N]| / √N ≤ 1` for every Sidon set `A ⊆ ℕ`.
This is FC's `erdos_329.variants.turan_1941`.

The counting bound is the swarm's accepted Erdős #30 window bound
`ErdosSwarm.Erdos30.card_le_sqrt_add_quarter_of_pos`: a Sidon set in `[1, N]` has at most
`√N + N^{1/4} + 1` elements. Writing `q = N^{1/4}`, this gives
`|A ∩ [1, N]| / √N ≤ 1 + (q + 1) / q²`, and the error term tends to `0` as `N → ∞`.
-/

open Filter

namespace ErdosSwarm.Erdos329

/-- The Erdős–Turán window bound in the normalisation of FC #329: for `N ≥ 1` and
`q = N^{1/4}`, `|B ∩ [1, N]| / √N ≤ 1 + (q + 1) / q²`. -/
theorem sqrtPartialDensity_le_one_add {B : Set ℕ} (hB : IsSidon B) {N : ℕ} (hN : 1 ≤ N) :
    _root_.Erdos329.sqrtPartialDensity B N ≤
      1 + ((N : ℝ) ^ (4⁻¹ : ℝ) + 1) / ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 2 := by
  classical
  unfold _root_.Erdos329.sqrtPartialDensity
  set F := (Finset.Icc 1 N).filter (· ∈ B)
  have hF : B ∩ Set.Icc 1 N = (F : Set ℕ) := by
    ext x
    simp only [F, Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hF, Set.ncard_coe_finset]
  have hc := ErdosSwarm.Erdos30.card_le_sqrt_add_quarter_of_pos hN
    (Finset.filter_subset (· ∈ B) (Finset.Icc 1 N))
    (Set.IsSidon.subset hB fun x hx => (Finset.mem_filter.mp hx).2)
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hq
  have hq4 : q ^ 4 = N := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hsqrt : Real.sqrt N = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt] at hc ⊢
  have hq2 : 0 < q ^ 2 := by positivity
  rw [div_le_iff₀ hq2, add_mul, div_mul_cancel₀ _ hq2.ne', one_mul]
  linarith

/-- The normalised partial density of any set is nonnegative. -/
theorem sqrtPartialDensity_nonneg (B : Set ℕ) (N : ℕ) :
    0 ≤ _root_.Erdos329.sqrtPartialDensity B N := by
  unfold _root_.Erdos329.sqrtPartialDensity
  positivity

/-- **Erdős–Turán (1941).** Every Sidon set `B ⊆ ℕ` has `lim sup |B ∩ [1, N]| / √N ≤ 1`. -/
theorem sidonUpperDensity_le_one {B : Set ℕ} (hB : IsSidon B) :
    _root_.Erdos329.sidonUpperDensity B ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold _root_.Erdos329.sidonUpperDensity
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (sqrtPartialDensity_nonneg B)) ?_
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 / ε), eventually_ge_atTop 1] with N hqε hN
  refine (sqrtPartialDensity_le_one_add hB hN).trans ?_
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hεq : 2 ≤ ε * q := by
    rw [div_le_iff₀ hε] at hqε
    linarith
  have hq2 : 0 < q ^ 2 := by positivity
  have : (q + 1) / q ^ 2 ≤ ε := by
    rw [div_le_iff₀ hq2]
    nlinarith
  linarith

end ErdosSwarm.Erdos329
