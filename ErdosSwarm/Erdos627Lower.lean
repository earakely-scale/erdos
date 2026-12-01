import ErdosSwarm.Erdos627
import ErdosSwarm.Erdos627Ramsey
import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős Problem 627: lower bound for the maximum chromatic-to-clique ratio

The Ramsey counting argument supplies a graph with clique and independence numbers at most
`⌈log₂(n²)⌉ - 1`. Every optimal colouring then has at least `n / (⌈log₂(n²)⌉ - 1)` colours.
-/

namespace ErdosSwarm.Erdos627

open Filter SimpleGraph

private theorem cliqueNum_le_of_cliqueFree {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree k) : G.cliqueNum ≤ k - 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra! h
  exact (CliqueFree.mono (show k ≤ G.cliqueNum by omega) hG) s hs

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
  have hω : G.cliqueNum ≤ k - 1 := cliqueNum_le_of_cliqueFree hG
  have hα : G.indepNum ≤ k - 1 := by simpa using cliqueNum_le_of_cliqueFree hcG
  have hcard : n ≤ G.chromaticNumber.toNat * G.indepNum := by
    simpa using card_le_chromaticNumber_mul_indepNum G
  have hχ := hcard.trans (Nat.mul_le_mul_left _ hα)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn₁
  have hklog : ((k - 1 : ℕ) : ℝ) < 2 * Real.logb 2 n := by
    have hpow : 2 ^ (k - 1) < n ^ 2 :=
      Nat.pow_pred_clog_lt_self (by decide) (by nlinarith)
    have hpow' : (2 : ℝ) ^ (k - 1) < (n : ℝ) ^ 2 := by exact_mod_cast hpow
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow'
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hχ' : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hχ
  have hω' : (G.cliqueNum : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hω
  have hωpos : (0 : ℝ) < G.cliqueNum := by
    let v : Fin n := ⟨0, by omega⟩
    have hs : G.IsClique (↑({v} : Finset (Fin n)) : Set (Fin n)) := by simp
    have hsCard : ({v} : Finset (Fin n)).card ≤ G.cliqueNum := hs.card_le_cliqueNum
    have h1 : 1 ≤ G.cliqueNum := by simpa using hsCard
    exact_mod_cast (show 0 < G.cliqueNum by omega)
  calc
    (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 n ^ 2) =
        (n : ℝ) / (2 * Real.logb 2 n) ^ 2 := by
      field_simp [hlog.ne']
      ring
    _ ≤ (G.chromaticNumber.toNat : ℝ) / G.cliqueNum := by
      apply (div_le_div_iff₀ (by positivity) hωpos).2
      calc (n : ℝ) * G.cliqueNum
          ≤ ((G.chromaticNumber.toNat : ℝ) * ((k - 1 : ℕ) : ℝ)) * ((k - 1 : ℕ) : ℝ) :=
            mul_le_mul hχ' hω' hωpos.le (by positivity)
        _ ≤ (G.chromaticNumber.toNat : ℝ) * (2 * Real.logb 2 n) ^ 2 := by
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hklog.le 2)
            (by positivity)
    _ ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
      unfold _root_.Erdos627.maxChromaticCliqueRatio
      exact le_ciSup (f := fun H : SimpleGraph (Fin n) ↦
        (H.chromaticNumber.toNat : ℝ) / H.cliqueNum) (Set.finite_range _).bddAbove G

theorem lower : type_of% @_root_.Erdos627.erdos_627.variants.lower := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (by positivity)).trans
    (lower_pointwise n hn)

end ErdosSwarm.Erdos627
