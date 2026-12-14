import FormalConjectures.ErdosProblems.«396»

/-!
# Erdős Problem 396 for `k ≤ 11`

Erdős Problem 396 asks whether for every `k` there is an `n` with
`n (n - 1) ⋯ (n - k) ∣ C(2n, n)`, i.e. `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`.
This file proves it for `k ≤ 11` (`erdos_396_le_11`), stated as the Formal Conjectures
`erdos_396` with the extra hypothesis `k ≤ 11`. The witnesses are
`n = 1, 2, 2480, 8178, 45153, 3648841, 7979090, 101130029, 339949252, 17609764994,
17609764994, 1070858041585` for `k = 0, 1, …, 11` (found by computation; that they are the
least such `n` is not proved here).

Method (Kummer's theorem, Mathlib's `padicValNat_choose`):
* `pow_dvd_centralBinom`: `p ^ e ∣ C(2n, n)` when `p` is prime, `2n < 2 ^ B`, and adding `n`
  to itself in base `p` has at least `e` carries among the digits `1, …, B - 1`.
* `list_prod_dvd`: a product of pairwise coprime divisors of `c` divides `c`.
* Each `case_k` writes `descFactorial n (k + 1)` as a product of prime powers
  (`decide +kernel`), checks that they are pairwise coprime (`decide +kernel`), proves each
  prime with `norm_num`, and counts the carries with `decide +kernel`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos396Small

open Nat Finset

/-- Kummer's theorem for `centralBinom n`: `p ^ e ∣ C(2n, n)` when at least `e` carries occur
when adding `n` to itself in base `p` (digits `1, …, B - 1`, where `2n < 2 ^ B`). -/
theorem pow_dvd_centralBinom {p e n B : ℕ} (hp : p.Prime) (hn0 : 0 < n) (hn : 2 * n < 2 ^ B)
    (h : e ≤ #{i ∈ Ico 1 B | p ^ i ≤ n % p ^ i + n % p ^ i}) : p ^ e ∣ centralBinom n := by
  have := Fact.mk hp
  have hb : log p (2 * n) < B :=
    log_lt_of_lt_pow (by omega) (hn.trans_le (Nat.pow_le_pow_left hp.two_le B))
  rw [padicValNat_dvd_iff_le (centralBinom_ne_zero n), centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega) hb, show 2 * n - n = n by omega]
  exact h

/-- A product of pairwise coprime divisors of `c` divides `c`. -/
theorem list_prod_dvd : ∀ (l : List ℕ) (c : ℕ), l.Pairwise Nat.Coprime → (∀ q ∈ l, q ∣ c) →
    l.prod ∣ c
  | [], c, _, _ => one_dvd c
  | q :: l, c, hp, h => by
    rw [List.pairwise_cons] at hp
    rw [List.prod_cons]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_list_prod_right_iff.2 hp.1)
      (h q List.mem_cons_self)
      (list_prod_dvd l c hp.2 fun q' hq' => h q' (List.mem_cons_of_mem q hq'))

theorem case_0 : descFactorial 1 1 ∣ centralBinom 1 := by
  decide +kernel

theorem case_1 : descFactorial 2 2 ∣ centralBinom 2 := by
  decide +kernel

theorem case_2 : descFactorial 2480 3 ∣ centralBinom 2480 := by
  have hD : descFactorial 2480 3 =
      [2 ^ 5, 3 ^ 1, 5 ^ 1, 7 ^ 1, 31 ^ 1, 37 ^ 1, 59 ^ 1, 67 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 13) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_3 : descFactorial 8178 4 ∣ centralBinom 8178 := by
  have hD : descFactorial 8178 4 =
      [2 ^ 5, 3 ^ 2, 5 ^ 2, 7 ^ 1, 13 ^ 1, 17 ^ 1, 29 ^ 1, 37 ^ 1, 47 ^ 1, 73 ^ 1,
      109 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 14) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_4 : descFactorial 45153 5 ∣ centralBinom 45153 := by
  have hD : descFactorial 45153 5 =
      [2 ^ 6, 3 ^ 3, 5 ^ 2, 7 ^ 1, 13 ^ 1, 17 ^ 1, 23 ^ 1, 29 ^ 1, 43 ^ 1, 83 ^ 1, 151 ^ 1, 163 ^ 1,
      173 ^ 1, 277 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 17) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_5 : descFactorial 3648841 6 ∣ centralBinom 3648841 := by
  have hD : descFactorial 3648841 6 =
      [2 ^ 6, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 19 ^ 1, 29 ^ 1, 41 ^ 1, 53 ^ 1, 61 ^ 1, 127 ^ 1, 157 ^ 1,
      383 ^ 1, 1171 ^ 1, 1187 ^ 1, 1361 ^ 1, 1427 ^ 1, 2339 ^ 1, 2557 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 23) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_6 : descFactorial 7979090 7 ∣ centralBinom 7979090 := by
  have hD : descFactorial 7979090 7 =
      [2 ^ 8, 3 ^ 3, 5 ^ 2, 7 ^ 1, 13 ^ 1, 17 ^ 1, 19 ^ 1, 29 ^ 1, 31 ^ 1, 37 ^ 1, 233 ^ 1, 331 ^ 1,
      379 ^ 1, 503 ^ 1, 509 ^ 1, 547 ^ 1, 569 ^ 1, 673 ^ 1, 709 ^ 1, 761 ^ 1, 3677 ^ 1,
      3919 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 24) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_7 : descFactorial 101130029 8 ∣ centralBinom 101130029 := by
  have hD : descFactorial 101130029 8 =
      [2 ^ 7, 3 ^ 2, 5 ^ 2, 7 ^ 3, 11 ^ 1, 13 ^ 1, 17 ^ 1, 19 ^ 1, 31 ^ 1, 37 ^ 1, 41 ^ 1, 43 ^ 1,
      83 ^ 1, 113 ^ 1, 149 ^ 1, 167 ^ 1, 347 ^ 1, 1039 ^ 1, 1187 ^ 1, 1597 ^ 1, 1657 ^ 1, 2543 ^ 1,
      3259 ^ 1, 5113 ^ 1, 6047 ^ 1, 12433 ^ 1, 14083 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 28) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_8 : descFactorial 339949252 9 ∣ centralBinom 339949252 := by
  have hD : descFactorial 339949252 9 =
      [2 ^ 12, 3 ^ 5, 5 ^ 4, 7 ^ 1, 11 ^ 1, 13 ^ 2, 23 ^ 1, 29 ^ 1, 41 ^ 1, 73 ^ 1, 79 ^ 1, 191 ^ 1,
      331 ^ 1, 491 ^ 1, 541 ^ 1, 701 ^ 1, 743 ^ 1, 859 ^ 1, 1279 ^ 1, 1583 ^ 1, 2383 ^ 1, 2539 ^ 1,
      4127 ^ 1, 5417 ^ 1, 6247 ^ 1, 6997 ^ 1, 20593 ^ 1, 25643 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 30) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_9 : descFactorial 17609764994 10 ∣ centralBinom 17609764994 := by
  have hD : descFactorial 17609764994 10 =
      [2 ^ 12, 3 ^ 6, 5 ^ 2, 7 ^ 2, 11 ^ 1, 13 ^ 1, 17 ^ 1, 23 ^ 1, 31 ^ 1, 59 ^ 1, 61 ^ 1, 71 ^ 1,
      89 ^ 1, 97 ^ 1, 109 ^ 1, 197 ^ 1, 223 ^ 1, 283 ^ 1, 293 ^ 1, 307 ^ 1, 313 ^ 1, 557 ^ 1,
      599 ^ 1, 733 ^ 1, 743 ^ 1, 1171 ^ 1, 3121 ^ 1, 8447 ^ 1, 28559 ^ 1, 32189 ^ 1, 51941 ^ 1,
      94351 ^ 1, 95633 ^ 1, 97973 ^ 1, 148429 ^ 1, 152909 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 36) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_10 : descFactorial 17609764994 11 ∣ centralBinom 17609764994 := by
  have hD : descFactorial 17609764994 11 =
      [2 ^ 15, 3 ^ 6, 5 ^ 2, 7 ^ 3, 11 ^ 1, 13 ^ 1, 17 ^ 1, 19 ^ 1, 23 ^ 1, 31 ^ 1, 59 ^ 1, 61 ^ 1,
      71 ^ 1, 89 ^ 1, 97 ^ 1, 109 ^ 1, 163 ^ 1, 197 ^ 1, 223 ^ 1, 283 ^ 1, 293 ^ 1, 307 ^ 1,
      313 ^ 1, 557 ^ 1, 599 ^ 1, 733 ^ 1, 743 ^ 1, 1171 ^ 1, 3121 ^ 1, 8447 ^ 1, 28559 ^ 1,
      32189 ^ 1, 51941 ^ 1, 94351 ^ 1, 95633 ^ 1, 97973 ^ 1, 101537 ^ 1, 148429 ^ 1,
      152909 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 36) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

theorem case_11 : descFactorial 1070858041585 12 ∣ centralBinom 1070858041585 := by
  have hD : descFactorial 1070858041585 12 =
      [2 ^ 12, 3 ^ 5, 5 ^ 4, 7 ^ 2, 11 ^ 1, 13 ^ 1, 17 ^ 1, 19 ^ 1, 23 ^ 1, 29 ^ 1, 31 ^ 1, 37 ^ 1,
      41 ^ 1, 53 ^ 1, 59 ^ 1, 61 ^ 1, 113 ^ 1, 131 ^ 1, 149 ^ 1, 233 ^ 1, 433 ^ 1, 691 ^ 1, 937 ^ 1,
      1319 ^ 1, 3779 ^ 1, 3967 ^ 1, 6703 ^ 1, 7927 ^ 1, 8663 ^ 1, 8929 ^ 1, 13613 ^ 1, 17789 ^ 1,
      19079 ^ 1, 19457 ^ 1, 19727 ^ 1, 24421 ^ 1, 30757 ^ 1, 42397 ^ 1, 44293 ^ 1, 74507 ^ 1,
      304301 ^ 1, 433229 ^ 1, 530711 ^ 1, 1323997 ^ 1, 1335371 ^ 1].prod := by
    decide +kernel
  rw [hD]
  refine list_prod_dvd _ _ (by decide +kernel) ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros <;>
    exact pow_dvd_centralBinom (B := 41) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

/-- FC `erdos_396` for `k ≤ 11`. -/
theorem erdos_396_le_11 : ∀ k : ℕ, k ≤ 11 → ∃ n : ℕ, descFactorial n (k + 1) ∣ centralBinom n := by
  intro k hk
  interval_cases k
  · exact ⟨1, case_0⟩
  · exact ⟨2, case_1⟩
  · exact ⟨2480, case_2⟩
  · exact ⟨8178, case_3⟩
  · exact ⟨45153, case_4⟩
  · exact ⟨3648841, case_5⟩
  · exact ⟨7979090, case_6⟩
  · exact ⟨101130029, case_7⟩
  · exact ⟨339949252, case_8⟩
  · exact ⟨17609764994, case_9⟩
  · exact ⟨17609764994, case_10⟩
  · exact ⟨1070858041585, case_11⟩

end ErdosSwarm.Erdos396Small
