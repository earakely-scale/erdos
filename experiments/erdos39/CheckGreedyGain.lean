import ErdosSwarm

/-! # Explicit and asymptotic gains from the project root -/

open ErdosSwarm.Erdos39 Finset Filter

example (N : ℕ) (hk : 10 ^ 12 ≤ (greedySidonStage N).card) :
    (6 * 10 ^ 10 + 5) * (N + 1) ≤ 10 ^ 10 * (greedySidonStage N).card ^ 3 :=
  greedy_cube_gain N hk

example : ∀ᶠ N : ℕ in atTop, (6 + 5 / 10 ^ 10 : ℝ) * N < ((greedySidonBelow N).card : ℝ) ^ 3 :=
  eventually_greedy_cube_gain

example : ∀ᶠ N : ℕ in atTop, (6 + 1 / 10 ^ 12 : ℝ) * N ≤
    ((Set.range greedySidon ∩ Set.Icc 1 N).ncard : ℝ) ^ 3 := by
  filter_upwards [eventually_greedy_cube_gain] with N hn
  rw [← coe_greedySidonBelow, Set.ncard_coe_finset]
  linarith only [hn, Nat.cast_nonneg (α := ℝ) N]

example (k : ℕ) (hk : 10 ^ 12 ≤ k) : (6 * 10 ^ 10 + 5) * greedySidon k ≤ 10 ^ 10 * k ^ 3 :=
  greedy_term_gain k hk

example (k : ℕ) (hk : 10 ^ 12 ≤ k) :
    (greedySidon k : ℝ) ≤ (k : ℝ) ^ 3 / (6 + 5 / 10 ^ 10) := by
  have h : (6 * 10 ^ 10 + 5 : ℝ) * greedySidon k ≤ 10 ^ 10 * (k : ℝ) ^ 3 := by
    exact_mod_cast greedy_term_gain k hk
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 6 + 5 / 10 ^ 10)).mpr
  linarith only [h]

#print axioms greedy_cube_gain
#print axioms eventually_greedy_cube_gain
#print axioms greedy_term_gain
