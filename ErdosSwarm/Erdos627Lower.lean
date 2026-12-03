import ErdosSwarm.Erdos627Ramsey
import ErdosSwarm.Erdos627RamseyThreshold
import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős Problem 627: lower bound for the maximum chromatic-to-clique ratio

The Ramsey counting argument supplies a graph with clique and independence numbers at most
`⌈log₂(n²)⌉ - 1`. Every optimal colouring then has at least `n / (⌈log₂(n²)⌉ - 1)` colours.
-/

namespace ErdosSwarm.Erdos627

open Filter SimpleGraph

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

end ErdosSwarm.Erdos627
