import FormalConjectures.ErdosProblems.«5»
import ErdosSwarm.Erdos5Lower
import ErdosSwarm.Erdos5Telescope

/-!
# Erdős #5: normalized gaps are at least `c > 0` infinitely often

If `normalizedGap n < c` for all large `n`, the gaps telescope to `p_N − 2 ≤ C₀ + c · N · log N`,
which contradicts `le_nth_prime` (`c' · N · log N ≤ p_N`) once `c = c' / 2`.
-/

open Real Filter Erdos5

namespace ErdosSwarm.Erdos5

theorem frequently_le_normalizedGap : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, c ≤ normalizedGap n := by
  obtain ⟨c', hc', hlow⟩ := le_nth_prime
  refine ⟨c' / 2, by positivity, ?_⟩
  intro hev
  simp only [not_le] at hev
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 2))
  set C₀ : ℝ := ∑ n ∈ Finset.range N₀, (primeGap n : ℝ)
  -- The partial sums of the gaps are at most `C₀ + (c'/2) · N · log N`.
  have hsum : ∀ N, N₀ ≤ N →
      ((Nat.nth Nat.Prime N : ℕ) : ℝ) - 2 ≤ C₀ + c' / 2 * N * Real.log N := by
    intro N hN
    have h2 : 2 ≤ Nat.nth Nat.Prime N := (Nat.prime_nth_prime N).two_le
    have htel := sum_primeGap N
    have hcast : ((Nat.nth Nat.Prime N : ℕ) : ℝ) - 2 = ∑ n ∈ Finset.range N, (primeGap n : ℝ) := by
      rw [← Nat.cast_sum, htel, Nat.cast_sub h2]; norm_num
    rw [hcast, ← Finset.sum_range_add_sum_Ico _ hN]
    gcongr
    have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    calc ∑ n ∈ Finset.Ico N₀ N, (primeGap n : ℝ)
        ≤ ∑ n ∈ Finset.Ico N₀ N, c' / 2 * Real.log N := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Ico] at hn
          obtain ⟨hlt, hn2⟩ := hN₀ n hn.1
          have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
          rw [normalizedGap, div_lt_iff₀ hlogpos] at hlt
          have : Real.log n ≤ Real.log N :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.2.le)
          nlinarith
      _ = (N - N₀ : ℕ) * (c' / 2 * Real.log N) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ c' / 2 * N * Real.log N := by
          have : ((N - N₀ : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N N₀
          have : 0 ≤ c' / 2 * Real.log N := by positivity
          nlinarith
  -- `N · log N → ∞` contradicts the two bounds.
  have htend : Tendsto (fun N : ℕ => (N : ℝ) * Real.log N) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N, hN1, hN2, hN3⟩ := (hlow.and ((eventually_ge_atTop N₀).and
    (htend.eventually_gt_atTop (2 * (C₀ + 2) / c')))).exists
  have h := hsum N hN2
  have : c' / 2 * (N * Real.log N) > C₀ + 2 := by
    have := (div_lt_iff₀ hc').1 hN3
    linarith
  nlinarith

end ErdosSwarm.Erdos5
