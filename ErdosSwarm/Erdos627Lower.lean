import ErdosSwarm.Erdos627Ramsey
import ErdosSwarm.Erdos627RamseyThreshold
import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős Problem 627: lower bound for the maximum chromatic-to-clique ratio

The Ramsey counting argument supplies a graph with clique and independence numbers at most
`⌈log₂(n²)⌉ - 1`. Every optimal colouring then has at least `n / (⌈log₂(n²)⌉ - 1)` colours.

If `log₂ R(k,k) / k → ℓ`, the finite diagonal Ramsey threshold gives an eventual lower
bound with coefficient `ℓ² - ε` for every `ε > 0`.
-/

namespace ErdosSwarm.Erdos627

open Filter SimpleGraph
open scoped Topology

/-- For every `n ≥ 3`, the maximal ratio is at least `n / (4 * log₂(n)²)`. -/
theorem lower_pointwise (n : ℕ) (hn : 3 ≤ n) :
    (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  classical
  let k := Nat.clog 2 (n ^ 2)
  have hk : 3 ≤ k := by
    have hpow : 2 ^ 2 < n ^ 2 := by nlinarith
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).2 hpow
    omega
  obtain ⟨G, hG, hcG⟩ := exists_cliqueFree_compl_cliqueFree n k
    (two_mul_choose_lt n k hk (Nat.le_pow_clog (by decide) (n ^ 2)))
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn₁
  have hklog : ((k - 1 : ℕ) : ℝ) < 2 * Real.logb 2 n := by
    have hpow : 2 ^ (k - 1) < n ^ 2 :=
      Nat.pow_pred_clog_lt_self (by decide) (by nlinarith)
    have hpow' : (2 : ℝ) ^ (k - 1) < (n : ℝ) ^ 2 := by exact_mod_cast hpow
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow'
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have bound (H : SimpleGraph (Fin n)) (hH : H.CliqueFree k) :
      (H.cliqueNum : ℝ) ≤ 2 * Real.logb 2 n := by
    have hlt : H.cliqueNum < k := lt_of_not_ge fun h => (not_cliqueFree_iff_le_cliqueNum H k).2 h hH
    exact le_trans (by exact_mod_cast (show H.cliqueNum ≤ k - 1 by omega)) hklog.le
  calc
    (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 n ^ 2) =
        (n : ℝ) / (2 * Real.logb 2 n) ^ 2 := by
      field_simp [hlog.ne']
      ring
    _ ≤ _root_.Erdos627.maxChromaticCliqueRatio n :=
      div_sq_le_maxChromaticCliqueRatio_of_graph G (bound G hG) (by simpa using bound Gᶜ hcG)

theorem lower : type_of% @_root_.Erdos627.erdos_627.variants.lower := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (by positivity)).trans
    (lower_pointwise n hn)

/-- Assuming the diagonal Ramsey growth rate tends to `ℓ`, the normalized maximal
chromatic-to-clique ratio is eventually at least `ℓ² - ε` for each `ε > 0`. -/
theorem lower_of_tendsto_logb_diagonalRamsey {ℓ : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (ℓ ^ 2 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  intro ε hε
  rcases le_or_gt (ℓ ^ 2 - ε) 0 with hsmall | hpos
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (mul_le_mul_of_nonneg_right (hsmall.trans (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (by positivity)).trans (lower_pointwise n hn)
  let L (n : ℕ) := Real.logb 2 n
  have hL0 (n : ℕ) : 0 ≤ L n := by
    dsimp [L, Real.logb]
    positivity
  have hLmono : Monotone L := by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simpa [L] using hL0 b
    exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha) (by exact_mod_cast hab)
  have hℓ : 0 ≤ ℓ := ge_of_tendsto' hlim fun k => div_nonneg (hL0 _) (Nat.cast_nonneg k)
  let c := Real.sqrt (ℓ ^ 2 - ε)
  have hc : 0 < c := Real.sqrt_pos.2 hpos
  have hcℓ : c < ℓ := (Real.sqrt_lt hpos.le hℓ).2 (sub_lt_self _ hε)
  let k (n : ℕ) := ⌊L n / c⌋₊
  have hL : Tendsto L atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp (hL.atTop_div_const hc)
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    ((tendsto_add_atTop_nat 1).comp hk).eventually (hlim.eventually (lt_mem_nhds hcℓ))]
    with n hkn hgrowth
  -- Since L(n)/c < k(n)+1, diagonal growth puts n strictly below the Ramsey threshold.
  have hnext : L n < c * ((k n + 1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).1 (Nat.lt_succ_floor (L n / c))
  have hRamsey : n < diagonalRamsey (k n + 1) :=
    hLmono.reflect_lt (hnext.trans ((lt_div_iff₀ (by positivity)).1 hgrowth))
  -- Since k(n) ≤ L(n)/c, the finite bound n/k(n)² gives the coefficient c².
  have hfloor : (k n : ℝ) ≤ L n / c := Nat.floor_le (div_nonneg (hL0 n) hc.le)
  calc (ℓ ^ 2 - ε) * ((n : ℝ) / L n ^ 2) = (n : ℝ) / (L n / c) ^ 2 := by
         rw [div_pow, div_div_eq_mul_div, show c ^ 2 = ℓ ^ 2 - ε from Real.sq_sqrt hpos.le]
         ring
       _ ≤ (n : ℝ) / (k n : ℝ) ^ 2 :=
         div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
           (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2)
       _ ≤ _ := div_sq_le_maxChromaticCliqueRatio_of_lt_diagonalRamsey hRamsey

end ErdosSwarm.Erdos627
