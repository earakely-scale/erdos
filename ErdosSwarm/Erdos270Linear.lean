import FormalConjectures.ErdosProblems.«270»

/-!
# Erdős #270, the linear case: `∑_{m ≥ 1} 1/((m+1)⋯(2m))` is irrational

FC's `series id` is `∑_{n ≥ 0} 1/P n` with `P n = (n+2)(n+3)⋯(2n+2)`. Since
`P (n+1) = 2(2n+3) P n`, every `P m` with `m ≤ N` divides `P N`, so `P N` times the partial sum
up to `N` is an integer, while `P N` times the tail is in `(0, 1/(2N+3)]`. If the series were
`a/b`, then `b · P N` times the tail would be an integer in `(0, 1)` once `2N + 3 > b`.
-/

open Filter Finset

namespace ErdosSwarm.Erdos270

/-- The `n`-th denominator of `series id`: `P n = (n+2)(n+3)⋯(2n+2)`. -/
def P (n : ℕ) : ℕ := ∏ i ∈ Icc (n + 2) (n + 1 + (n + 1)), i

lemma P_zero : P 0 = 2 := rfl

lemma P_succ (n : ℕ) : P (n + 1) = 2 * (2 * n + 3) * P n := by
  have h1 : ∏ i ∈ Icc (n + 2) (2 * n + 4), i = (n + 2) * P (n + 1) := by
    rw [Icc_eq_cons_Ioc (by omega), prod_cons, ← Icc_add_one_left_eq_Ioc]
    unfold P
    rw [show n + 1 + 1 + (n + 1 + 1) = 2 * n + 4 by ring, show n + 1 + 2 = n + 2 + 1 by ring]
  have h2 : ∏ i ∈ Icc (n + 2) (2 * n + 4), i = P n * (2 * n + 3) * (2 * n + 4) := by
    rw [show 2 * n + 4 = (2 * n + 3) + 1 by ring, prod_Icc_succ_top (by omega),
      show 2 * n + 3 = (n + 1 + (n + 1)) + 1 by ring, prod_Icc_succ_top (by omega)]
    rfl
  have h3 : (n + 2) * P (n + 1) = (n + 2) * (2 * (2 * n + 3) * P n) := by
    rw [← h1, h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h3

lemma P_pos (n : ℕ) : 0 < P n := by
  induction n with
  | zero => rw [P_zero]; norm_num
  | succ n ih => rw [P_succ]; positivity

/-- `2^k P n ≤ P (n + k)`. -/
lemma pow_mul_P_le (n k : ℕ) : 2 ^ k * P n ≤ P (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, P_succ, pow_succ]
    have : 2 ≤ 2 * (2 * (n + k) + 3) := by omega
    calc 2 ^ k * 2 * P n = 2 * (2 ^ k * P n) := by ring
      _ ≤ 2 * (2 * (n + k) + 3) * P (n + k) := Nat.mul_le_mul this ih

lemma P_dvd {m N : ℕ} (h : m ≤ N) : P m ∣ P N := by
  induction N, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ N _ ih => rw [P_succ]; exact ih.mul_left _

/-- The terms of `series id`. -/
noncomputable def t (n : ℕ) : ℝ := ((P n : ℕ) : ℝ)⁻¹

lemma t_pos (n : ℕ) : 0 < t n := by
  have := P_pos n; unfold t; positivity

/-- `t (n + k) ≤ (1/2)^k t n`. -/
lemma t_add_le (n k : ℕ) : t (n + k) ≤ (1 / 2) ^ k * t n := by
  have h := pow_mul_P_le n k
  have hP := P_pos n
  unfold t
  rw [one_div_pow, one_div, ← mul_inv]
  apply inv_anti₀ (by positivity)
  exact_mod_cast h

lemma summable_t : Summable t := by
  refine Summable.of_nonneg_of_le (fun n => (t_pos n).le) (fun n => ?_)
    (summable_geometric_two.mul_right (t 0))
  simpa using t_add_le 0 n

lemma series_id_eq : _root_.Erdos270.series id = ∑' n, t n := by
  unfold _root_.Erdos270.series t P
  congr 1
  ext n
  simp

/-- `P N` times the tail after `N` is at most `1/(2N+3)`. -/
lemma P_mul_tail_le (N : ℕ) :
    (P N : ℝ) * ∑' i, t (i + (N + 1)) ≤ 1 / (2 * N + 3) := by
  have hs : Summable fun i => t (i + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).2 summable_t
  have hle : ∑' i, t (i + (N + 1)) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * t (N + 1) := by
    refine hs.tsum_le_tsum (fun i => ?_) (summable_geometric_two.mul_right _)
    rw [add_comm i]
    exact t_add_le (N + 1) i
  rw [tsum_mul_right, tsum_geometric_two] at hle
  have hP := P_pos N
  have hPr : (0 : ℝ) < P N := by exact_mod_cast hP
  have ht : t (N + 1) = (P N : ℝ)⁻¹ / (2 * (2 * N + 3)) := by
    unfold t; rw [P_succ]; push_cast; field_simp
  rw [ht] at hle
  calc (P N : ℝ) * ∑' i, t (i + (N + 1))
      ≤ (P N : ℝ) * (2 * ((P N : ℝ)⁻¹ / (2 * (2 * N + 3)))) :=
        mul_le_mul_of_nonneg_left hle hPr.le
    _ = 1 / (2 * N + 3) := by field_simp

/-- `P N` times the partial sum up to `N` is a natural number. -/
lemma exists_nat_P_mul_sum (N : ℕ) :
    ∃ K : ℕ, (P N : ℝ) * ∑ m ∈ range (N + 1), t m = K := by
  refine ⟨∑ m ∈ range (N + 1), P N / P m, ?_⟩
  rw [mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hPm : ((P m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (P_pos m).ne'
  rw [Nat.cast_div (P_dvd hmN) hPm]
  unfold t
  ring

/-- **Erdős #270, linear case** (Crmarić–Kovač): `∑_{m ≥ 1} 1/((m+1)⋯(2m))` is irrational. -/
theorem linear : Irrational (_root_.Erdos270.series id) := by
  rw [series_id_eq]
  rintro ⟨q, hq⟩
  set N := q.den with hN
  have hsplit := summable_t.sum_add_tsum_nat_add (N + 1)
  set T := ∑' i, t (i + (N + 1)) with hT
  have hs : Summable fun i => t (i + (N + 1)) :=
    (summable_nat_add_iff (N + 1)).2 summable_t
  have hTpos : 0 < T := hs.tsum_pos (fun i => (t_pos _).le) 0 (t_pos _)
  have hTle := P_mul_tail_le N
  rw [← hT] at hTle
  obtain ⟨K, hK⟩ := exists_nat_P_mul_sum N
  have hqd : (q.num : ℝ) = q * N := by
    rw [hN]; exact_mod_cast (Rat.mul_den_eq_num q).symm
  have key : (N : ℝ) * ((P N : ℝ) * T) = ((q.num * P N - N * K : ℤ) : ℝ) := by
    push_cast
    rw [hqd, hq, ← hsplit, ← hK]
    ring
  have hden : (0 : ℝ) < N := by rw [hN]; exact_mod_cast q.pos
  have hPr : (0 : ℝ) < P N := by exact_mod_cast P_pos N
  have hz0 : (0 : ℝ) < ((q.num * P N - N * K : ℤ) : ℝ) := by
    rw [← key]; positivity
  have hz1 : ((q.num * P N - N * K : ℤ) : ℝ) < 1 := by
    rw [← key]
    calc (N : ℝ) * ((P N : ℝ) * T) ≤ N * (1 / (2 * N + 3)) :=
          mul_le_mul_of_nonneg_left hTle hden.le
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
  have h0 : 0 < q.num * P N - N * K := by exact_mod_cast hz0
  have h1 : q.num * P N - N * K < 1 := by exact_mod_cast hz1
  omega

end ErdosSwarm.Erdos270
