import FormalConjectures.ErdosProblems.«389»
import ErdosSwarm.Erdos389SmallWalk

/-!
# Erdős Problem 389 for `n ≤ 11`

Formal Conjectures' `Erdos389.erdos_389` (FC `389.lean`, line 37, `research open`) asks whether
every `n ≥ 1` has a `k ≥ 1` with
`n (n + 1) ⋯ (n + k - 1) ∣ (n + k) (n + k + 1) ⋯ (n + 2k - 1)`.
This file proves it for `1 ≤ n ≤ 11` (`erdos_389_of_le_eleven`). For each of these `n` it also
proves which `k` is the **least** one (`isLeast_one` … `isLeast_eleven`):

| `n` | 1 | 2 | 3 | 4   | 5   | 6    | 7   | 8    | 9    | 10    | 11    |
|-----|---|---|---|-----|-----|------|-----|------|------|-------|-------|
| `k` | 1 | 5 | 4 | 207 | 206 | 2475 | 984 | 8171 | 8170 | 45144 | 45143 |

These agree with Bhavik Mehta's values, which FC's docstring cites. The `n = 4` case is FC's
`Erdos389.erdos_389.variants.mehta_four` (`IsLeast … 207`, FC `389.lean`, line 46). FC's own proof
trusts compiled code (`Lean.ofReduceBool`). Here it is `mehta_four`, proved by `decide +kernel`.

**Method.** `leastCheck n fuel k A B` walks `k, k + 1, …`. It keeps `A = n.ascFactorial k` and
`B = (n + k).ascFactorial k` up to date with one multiplication and one exact division per step
(`step_B`). At each step before the last it checks `A ∤ B`, and at the last step it checks
`A ∣ B`. `leastCheck_spec` proves this reading. The kernel does the big-number arithmetic with
GMP. For `n = 10` the products have about 220000 decimal digits.

The walks themselves live in `ErdosSwarm.Erdos389SmallWalk` (`walk_one` … `walk_eleven`), which
imports only `Mathlib.Data.Nat.Factorial.Basic`. There each long walk is cut into
`decide +kernel` runs of at most 1500 steps, one theorem each, checked one at a time. Each run
restarts from balanced products for `A` and `B`, so the kernel's cache never holds a whole walk.
A single run over all of `n = 10` peaked at about 15 GB of memory. `isLeast_of_walk` turns a walk into `IsLeast (goodSet n) K`.

The statement for all `n` is open, so this is a **partial result** of `erdos_389`, and there is
no `Results` entry.
-/

namespace ErdosSwarm.Erdos389Small

open Finset Nat

/-- FC's set of good `k` for a given `n`, as in `Erdos389.erdos_389.variants.mehta_four`. -/
def goodSet (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)}

/-- `goodSet n` written with `ascFactorial`. -/
theorem mem_goodSet {n k : ℕ} :
    k ∈ goodSet n ↔ 1 ≤ k ∧ n.ascFactorial k ∣ (n + k).ascFactorial k := by
  rw [ascFactorial_eq_prod_range, ascFactorial_eq_prod_range]
  exact Iff.rfl

/-- One `leastCheck` run from `k = 1` (where `A = n` and `B = n + 1`) gives the least good `K`. -/
theorem isLeast_of_leastCheck {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (h : leastCheck n (K - 1) 1 n (n + 1) = true) : IsLeast (goodSet n) K := by
  have h1 : n.ascFactorial 1 = n := by simp [ascFactorial_succ]
  have h2 : (n + 1).ascFactorial 1 = n + 1 := by simp [ascFactorial_succ]
  have hc : leastCheck n (K - 1) 1 (n.ascFactorial 1) ((n + 1).ascFactorial 1) = true := by
    rw [h1, h2]
    exact h
  obtain ⟨hno, hyes⟩ := leastCheck_spec hn (K - 1) 1 hc
  have e : 1 + (K - 1) = K := by omega
  rw [e] at hyes
  refine ⟨mem_goodSet.2 ⟨hK, hyes⟩, fun k hk => ?_⟩
  rw [mem_goodSet] at hk
  by_contra hlt
  exact hno k hk.1 (by omega) hk.2

/-- A walk from `ErdosSwarm.Erdos389SmallWalk` gives the least good `K`. -/
theorem isLeast_of_walk {n K : ℕ} (hK : 1 ≤ K)
    (h : NoDivOn n 1 K ∧ n.ascFactorial K ∣ (n + K).ascFactorial K) : IsLeast (goodSet n) K := by
  refine ⟨mem_goodSet.2 ⟨hK, h.2⟩, fun k hk => ?_⟩
  rw [mem_goodSet] at hk
  by_contra hlt
  exact h.1 k hk.1 (by omega) hk.2

theorem isLeast_one : IsLeast (goodSet 1) 1 :=
  isLeast_of_walk (by norm_num) walk_one

theorem isLeast_two : IsLeast (goodSet 2) 5 :=
  isLeast_of_walk (by norm_num) walk_two

theorem isLeast_three : IsLeast (goodSet 3) 4 :=
  isLeast_of_walk (by norm_num) walk_three

theorem isLeast_four : IsLeast (goodSet 4) 207 :=
  isLeast_of_walk (by norm_num) walk_four

theorem isLeast_five : IsLeast (goodSet 5) 206 :=
  isLeast_of_walk (by norm_num) walk_five

theorem isLeast_six : IsLeast (goodSet 6) 2475 :=
  isLeast_of_walk (by norm_num) walk_six

theorem isLeast_seven : IsLeast (goodSet 7) 984 :=
  isLeast_of_walk (by norm_num) walk_seven

theorem isLeast_eight : IsLeast (goodSet 8) 8171 :=
  isLeast_of_walk (by norm_num) walk_eight

theorem isLeast_nine : IsLeast (goodSet 9) 8170 :=
  isLeast_of_walk (by norm_num) walk_nine

theorem isLeast_ten : IsLeast (goodSet 10) 45144 :=
  isLeast_of_walk (by norm_num) walk_ten

theorem isLeast_eleven : IsLeast (goodSet 11) 45143 :=
  isLeast_of_walk (by norm_num) walk_eleven

/-- FC's `Erdos389.erdos_389.variants.mehta_four`, proved by `decide +kernel`, so the kernel
checks it without trusting compiled code. -/
theorem mehta_four : type_of% @Erdos389.erdos_389.variants.mehta_four :=
  isLeast_four

/-- FC's `Erdos389.erdos_389` for `n ≤ 11`. This is a partial result of a research-open
statement. -/
theorem erdos_389_of_le_eleven :
    ∀ n ≥ 1, n ≤ 11 →
      ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  intro n hn1 hn11
  obtain ⟨K, hK⟩ : ∃ K, IsLeast (goodSet n) K := by
    interval_cases n
    exacts [⟨_, isLeast_one⟩, ⟨_, isLeast_two⟩, ⟨_, isLeast_three⟩, ⟨_, isLeast_four⟩,
      ⟨_, isLeast_five⟩, ⟨_, isLeast_six⟩, ⟨_, isLeast_seven⟩, ⟨_, isLeast_eight⟩,
      ⟨_, isLeast_nine⟩, ⟨_, isLeast_ten⟩, ⟨_, isLeast_eleven⟩]
  exact ⟨K, hK.1.1, hK.1.2⟩

end ErdosSwarm.Erdos389Small
