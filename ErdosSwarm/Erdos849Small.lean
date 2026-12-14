import FormalConjectures.ErdosProblems.«849»

/-!
# Erdős Problem 849 for `t ≤ 4`

Formal Conjectures' `Erdos849.erdos_849` (FC `849.lean`, line 33, `research open`) asks whether,
for every `t ≥ 1`, some `a` has exactly `t` solutions `n` of `choose n k = a` with `1 ≤ k` and
`2 * k ≤ n`. This file proves the cases `t = 1, 2, 3, 4` (`erdos_849_of_le_four`), with
`a = 2, 6, 120, 3003`. The solution sets are

* `2`: `{2}`;
* `6`: `{4, 6}` (`6 = C(6, 1) = C(4, 2)`);
* `120`: `{10, 16, 120}` (`120 = C(10, 3) = C(16, 2)`);
* `3003`: `{14, 15, 78, 3003}` (`3003 = C(14, 6) = C(15, 5) = C(78, 2)`).

Method (`mem_iff`): `k = 1` gives `n = a`. For `2 ≤ k ≤ n / 2`, `choose n 2 ≤ choose n k`
(`choose_two_le_choose`, from `Nat.choose_le_succ_of_lt_half_left`), so `choose n 2 ≤ a` and
`n < N` whenever `a < choose N 2`. `decide +kernel` checks the remaining `n < N` and `2 ≤ k ≤ n / 2`,
with `choose n k = n.descFactorial k / k !`.

No `a` with five or more solutions is known, so this is a **partial result** of `erdos_849`, and
there is no `Results` entry.
-/

namespace ErdosSwarm.Erdos849Small

open Nat

/-- `choose n k` increases in `k` from `k = 2` up to `n / 2`. -/
theorem choose_two_le_choose {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n / 2) :
    n.choose 2 ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (choose_le_succ_of_lt_half_left (by omega))

/-- Whether some `2 ≤ k ≤ n / 2` has `n.descFactorial k / k ! = a` (that is, `choose n k = a`). -/
def hasBig (a n : ℕ) : Bool :=
  (List.range' 2 (n / 2 - 1)).any fun k => n.descFactorial k / k ! == a

theorem hasBig_iff {a n : ℕ} :
    hasBig a n = true ↔ ∃ k, 2 ≤ k ∧ k ≤ n / 2 ∧ n.descFactorial k / k ! = a := by
  simp only [hasBig, List.any_eq_true, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, h⟩
    exact ⟨k, hk1, by omega, h⟩
  · rintro ⟨k, hk1, hk2, h⟩
    exact ⟨k, ⟨hk1, by omega⟩, h⟩

/-- For `2 ≤ a < choose N 2`, the solutions of `choose n k = a` with `1 ≤ k`, `2 * k ≤ n` are
`n = a` (from `k = 1`) and the `n < N` with a solution `2 ≤ k ≤ n / 2`. -/
theorem mem_iff {a N n : ℕ} (ha : 2 ≤ a) (hN : a < N.choose 2) :
    (∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a) ↔
      n = a ∨ (n < N ∧ hasBig a n = true) := by
  constructor
  · rintro ⟨k, hk1, hkn, rfl⟩
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · exact Or.inl (choose_one_right n).symm
    · refine Or.inr ⟨?_, hasBig_iff.2 ⟨k, hk2, by omega,
        (choose_eq_descFactorial_div_factorial n k).symm⟩⟩
      by_contra hn
      have h1 : N.choose 2 ≤ n.choose 2 := choose_le_choose 2 (by omega)
      have h2 : n.choose 2 ≤ n.choose k := choose_two_le_choose hk2 (by omega)
      omega
  · rintro (rfl | ⟨-, hb⟩)
    · exact ⟨1, le_rfl, by omega, choose_one_right _⟩
    · obtain ⟨k, hk1, hk2, hka⟩ := hasBig_iff.1 hb
      exact ⟨k, by omega, by omega, by rw [choose_eq_descFactorial_div_factorial]; exact hka⟩

/-- The solution set of FC's `erdos_849` for `a`, as `a` plus a finite filter below `N`. -/
theorem sols_eq {a N : ℕ} (ha : 2 ≤ a) (hN : a < N.choose 2) :
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a} =
      insert a ↑((Finset.range N).filter fun n => hasBig a n) := by
  ext n
  rw [Set.mem_insert_iff, Finset.coe_filter]
  show _ ↔ n = a ∨ (n ∈ Finset.range N ∧ hasBig a n = true)
  rw [Finset.mem_range]
  exact mem_iff ha hN

/-- `a = 2` has exactly one solution, `n = 2`. -/
theorem sols_two : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 2} = {2} := by
  rw [sols_eq (N := 3) le_rfl (by decide),
    show ((Finset.range 3).filter fun n => hasBig 2 n) = ∅ by decide +kernel]
  simp

/-- `a = 6` has exactly two solutions, `n = 4, 6`. -/
theorem sols_six : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 6} = {4, 6} := by
  rw [sols_eq (N := 5) (by norm_num) (by decide),
    show ((Finset.range 5).filter fun n => hasBig 6 n) = {4} by decide +kernel]
  ext n
  simp only [Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `a = 120` has exactly three solutions, `n = 10, 16, 120`. -/
theorem sols_120 :
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 120} = {10, 16, 120} := by
  rw [sols_eq (N := 17) (by norm_num) (by decide),
    show ((Finset.range 17).filter fun n => hasBig 120 n) = {10, 16} by
        decide +kernel]
  ext n
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `a = 3003` has exactly four solutions, `n = 14, 15, 78, 3003`. -/
theorem sols_3003 :
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 3003} = {14, 15, 78, 3003} := by
  rw [sols_eq (N := 79) (by norm_num) (by decide),
    show ((Finset.range 79).filter fun n => hasBig 3003 n) = {14, 15, 78} by
        decide +kernel]
  ext n
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- FC's `erdos_849` for `t ≤ 4`: each `t ∈ {1, 2, 3, 4}` is the exact number of solutions for
some `a` (namely `a = 2, 6, 120, 3003`). -/
theorem erdos_849_of_le_four : ∀ t ≥ 1, t ≤ 4 → ∃ a : ℕ,
    {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t := by
  intro t ht1 ht4
  interval_cases t
  · exact ⟨2, by rw [sols_two, Set.ncard_singleton]⟩
  · exact ⟨6, by rw [sols_six, Set.ncard_pair (by norm_num)]⟩
  · exact ⟨120, by rw [sols_120, Set.ncard_eq_toFinset_card']; rfl⟩
  · exact ⟨3003, by rw [sols_3003, Set.ncard_eq_toFinset_card']; rfl⟩

end ErdosSwarm.Erdos849Small
