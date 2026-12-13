import ErdosSwarm.Erdos267RatioTwo

/-!
# Erdős #267: `∑ 1 / F(n_k)` stays irrational when `n_k` only eventually doubles

`ErdosSwarm.Erdos267.irrational_of_two_mul_le` needs `1 ≤ n 0` and `2 n_k ≤ n_{k+1}` for every
`k`. Here both conditions are only asked from an index `K₀` on.

* `irrational_of_eventually_two_mul_le`: if `1 ≤ n K₀` and `2 n_k ≤ n_{k+1}` for all `k ≥ K₀`,
  then `∑' k, 1 / F(n_k)` is irrational. The shifted sequence `k ↦ n (k + K₀)` satisfies the
  hypotheses of `irrational_of_two_mul_le`, so its sum is irrational. In particular it is not
  `0`, so the shifted series is summable (a non-summable `tsum` is `0`), and hence so is the
  whole series. The whole sum is the shifted sum plus the first `K₀` terms, which form a
  rational number.
-/

namespace ErdosSwarm.Erdos267

open Finset

/-- If `1 ≤ n K₀` and `2 n_k ≤ n_{k+1}` for every `k ≥ K₀`, then `∑' k, 1 / F(n_k)` is
irrational. -/
theorem irrational_of_eventually_two_mul_le (n : ℕ → ℕ) (K₀ : ℕ) (h0 : 1 ≤ n K₀)
    (h2 : ∀ k ≥ K₀, 2 * n k ≤ n (k + 1)) : Irrational (∑' k, (1 : ℝ) / Nat.fib (n k)) := by
  set f : ℕ → ℝ := fun k => 1 / Nat.fib (n k) with hf
  have hshift : Irrational (∑' k, f (k + K₀)) := by
    have h := irrational_of_two_mul_le (fun k => n (k + K₀)) (by simpa using h0)
      (fun k => by
        have := h2 (k + K₀) (Nat.le_add_left _ _)
        rwa [Nat.add_right_comm] at this)
    simpa [hf] using h
  have hsum : Summable fun k => f (k + K₀) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hshift
    exact hshift ⟨0, by simp⟩
  have hsplit := ((summable_nat_add_iff K₀).mp hsum).sum_add_tsum_nat_add K₀
  have hq : ∑ i ∈ range K₀, f i = ((∑ i ∈ range K₀, (1 : ℚ) / Nat.fib (n i) : ℚ) : ℝ) := by
    push_cast [hf]
    rfl
  show Irrational (∑' k, f k)
  rw [← hsplit, hq]
  exact hshift.ratCast_add _

end ErdosSwarm.Erdos267
