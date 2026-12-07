import FormalConjectures.ErdosProblems.«367»

/-!
# Erdős Problem 367: the trivial case `k ≤ 2`

FC's `Erdos367.B r n` is the `r`-full part of `n`, the product of the prime powers `p^a ∥ n` with
`a ≥ r`. The `research solved` statement `erdos_367.variants.k_le_two` (van Doorn's remark) says
that for `k ≤ 2` the product `∏_{n ≤ m < n + k} B₂(m)` is `O(n²)`.

Proof. `B r m` is a sub-product of `∏_{p^a ∥ m} p^a = m`, so `B r m ∣ m` for `m ≠ 0`, and
`B r 0 = 1` (empty product). Hence `B r m ≤ m + 1` for every `m`. Each of the `k` factors is then
at most `n + k ≤ n + 2`, so the product is at most `(n + 2)^2 ≤ 9 n²` for `n ≥ 1`.
-/

namespace ErdosSwarm.Erdos367

open _root_.Erdos367 Asymptotics Filter

/-- `B r m` divides `m` for `m ≠ 0`: it is a sub-product of the prime-power factorization. -/
theorem B_dvd (r : ℕ) {m : ℕ} (hm : m ≠ 0) : B r m ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- The empty product: `B r 0 = 1`. -/
theorem B_zero (r : ℕ) : B r 0 = 1 := by
  simp [B]

/-- `B r m ≤ m + 1` for every `m` (with `B r 0 = 1`). -/
theorem B_le_succ (r m : ℕ) : B r m ≤ m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [B_zero]
  · exact (Nat.le_of_dvd hm (B_dvd r hm.ne')).trans (Nat.le_succ m)

/-- For `k ≤ 2`, `∏_{n ≤ m < n + k} B r m ≤ (n + 2)^2`. -/
theorem prod_B_le {r k : ℕ} (hk : k ≤ 2) (n : ℕ) :
    ∏ m ∈ Finset.Ico n (n + k), B r m ≤ (n + 2) ^ 2 := by
  calc ∏ m ∈ Finset.Ico n (n + k), B r m ≤ (n + 2) ^ (Finset.Ico n (n + k)).card := by
        refine Finset.prod_le_pow_card _ _ _ fun m hm => ?_
        have := (Finset.mem_Ico.mp hm).2
        exact (B_le_succ r m).trans (by omega)
    _ = (n + 2) ^ k := by simp
    _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_right (by omega) hk

/-- For `k ≤ 2` and `n ≥ 1`, `∏_{n ≤ m < n + k} B r m ≤ 9 n²`. -/
theorem prod_B_le_nine_mul_sq {r k : ℕ} (hk : k ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ico n (n + k), B r m ≤ 9 * n ^ 2 := by
  refine (prod_B_le hk n).trans ?_
  nlinarith

/-- **Erdős #367, `variants.k_le_two`.** For `k ≤ 2`,
`∏_{n ≤ m < n + k} B₂(m) = O(n²)`. -/
theorem k_le_two : ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) := by
  intro k hk
  refine IsBigO.of_bound 9 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_natCast, Real.rpow_two, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast prod_B_le_nine_mul_sq hk hn

end ErdosSwarm.Erdos367
