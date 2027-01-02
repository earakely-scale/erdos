import ErdosSwarm.Erdos39BoundedDifferences

/-!
# Paying for one large prefix in a finite Hardy inequality

Retain a Cauchy–Schwarz term at index n. The shift U controls the
part of its energy that can also contribute to later partial sums.
This is the sequence estimate for comparing the two growth scales
of a Sidon set in Erdős #39 and #1191(i).
-/

namespace ErdosSwarm.Erdos39

open Finset

private lemma peak_step (p b d : ℝ) (hd : 0 < d) :
    p ^ 2 / (d + 1) ^ 2 + 2 * (p + b) ^ 2 / (d + 1) ≤
      2 * p ^ 2 / d + 4 * b ^ 2 := by
  have h : p ^ 2 / (d + 1) ^ 2 ≤ p ^ 2 / (d * (d + 1)) := by
    rw [sq (d + 1)]
    gcongr
    linarith
  refine (add_le_add_left h _).trans ?_
  field_simp
  nlinarith only [sq_nonneg (p - 2 * d * b), mul_nonneg hd.le (sq_nonneg b)]

private lemma reserve_prefix {n u k p e : ℝ} (hn : 0 < n) (hk : 1 ≤ k)
    (hs : k * n ≤ n + u + 1) (hp : p ^ 2 ≤ n * e) :
    (4 - 2 / k) * (p ^ 2 / n) + 2 * p ^ 2 / (n + u + 1) ≤ 4 * e := by
  have hk' : 0 < k := by linarith
  have ht : 2 * p ^ 2 / (n + u + 1) ≤ 2 / k * (p ^ 2 / n) := by
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs
  have he : p ^ 2 / n ≤ e := (div_le_iff₀ hn).mpr (by rwa [mul_comm])
  linarith only [he, ht]

/-- With P(i) the sum of the first i entries, keep a term for P(n)
and estimate the weighted sum of P(i)² starting at i = n. At n = 0
the first term vanishes by the real division convention. -/
theorem hardy_prefix_peak (b : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m)
    {U K : ℝ} (hu : 0 ≤ U) (hk : 1 ≤ K) (hs : K * n ≤ n + U + 1) :
    (4 - 2 / K) * ((∑ j ∈ range n, b j) ^ 2 / n) +
      (∑ i ∈ Ico n m, (∑ j ∈ range i, b j) ^ 2 / (i + U + 2 : ℝ) ^ 2) ≤
      4 * ∑ i ∈ range m, b i ^ 2 := by
  suffices h : (4 - 2 / K) * ((∑ j ∈ range n, b j) ^ 2 / n) +
      (∑ i ∈ Ico n m, (∑ j ∈ range i, b j) ^ 2 / (i + U + 2 : ℝ) ^ 2) +
      2 * (∑ j ∈ range m, b j) ^ 2 / (m + U + 1 : ℝ) ≤
        4 * ∑ i ∈ range m, b i ^ 2 from
    (le_add_of_nonneg_right (by positivity)).trans h
  induction m, hnm using Nat.le_induction with
  | base =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    simp only [Ico_self, sum_empty, add_zero]
    exact reserve_prefix (by exact_mod_cast hn) hk hs
      (by simpa using sq_sum_le_card_mul_sum_sq (s := range n) (f := b))
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, sum_range_succ, sum_range_succ]
    push_cast
    have ht := peak_step (∑ j ∈ range m, b j) (b m) (m + U + 1) (by positivity)
    rw [show (m : ℝ) + U + 1 + 1 = m + U + 2 by ring] at ht
    rw [show (m : ℝ) + 1 + U + 1 = m + U + 2 by ring]
    linarith only [ih, ht]

end ErdosSwarm.Erdos39
