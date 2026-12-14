import FormalConjectures.ErdosProblems.«1135»

/-!
# Erdős Problem 1135 (the Collatz conjecture) for small `n`

Formal Conjectures states the Collatz conjecture as `erdos_1135`
(`type_of% CollatzConjecture.collatz_conjecture`, research open): every `n > 0` reaches `1`
under `collatzStep`. This file proves it for `0 < n ≤ 10⁶` (`collatz_le_1000000`).

Method:
* `step`: `collatzStep` written with `Bool.rec`, which the kernel evaluates quickly (`step_eq`).
* `reaches_one_of_drop`: by strong induction, if every `2 ≤ n ≤ N` has an iterate below `n`,
  every `0 < n ≤ N` reaches `1` (iterates of a positive number stay positive).
* Even `n` drop in one step and `n ≡ 1 (mod 4)` in three (`drop_of_mod_four`).
* `drops n f x`: one of the first `f` terms of `x, step x, …` is below `n` (`exists_of_drops`).
  `chunk_k` checks `drops n 300 n` for every `n ≡ 3 (mod 4)` in a block, by `decide +kernel`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos1135Small

open CollatzConjecture

/-- `collatzStep`, written with `Bool.rec` for the kernel. -/
def step (n : ℕ) : ℕ := Bool.rec (3 * n + 1) (n / 2) (Nat.beq (n % 2) 0)

theorem step_eq (n : ℕ) : step n = collatzStep n := by
  unfold step collatzStep
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : Nat.beq (n % 2) 0 = true := by rw [h]; rfl
    rw [this, if_pos (Nat.even_iff.2 h)]
  · have : Nat.beq (n % 2) 0 = false := by rw [h]; rfl
    rw [this, if_neg (by rw [Nat.not_even_iff]; exact h)]

theorem step_of_even {n : ℕ} (h : n % 2 = 0) : step n = n / 2 := by
  unfold step; rw [h]; rfl

theorem step_of_odd {n : ℕ} (h : n % 2 = 1) : step n = 3 * n + 1 := by
  unfold step; rw [h]; rfl

theorem iterate_step_eq (k n : ℕ) : step^[k] n = collatzStep^[k] n := by
  have : step = collatzStep := funext step_eq
  rw [this]

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  rw [step_eq]; unfold collatzStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h; omega
  · omega

theorem iterate_pos {x : ℕ} (hx : 0 < x) : ∀ k, 0 < step^[k] x
  | 0 => hx
  | k + 1 => by rw [Function.iterate_succ_apply']; exact step_pos (iterate_pos hx k)

/-- If every `2 ≤ n ≤ N` has an iterate below `n`, every `0 < n ≤ N` reaches `1`. -/
theorem reaches_one_of_drop (N : ℕ) (h : ∀ n, 2 ≤ n → n ≤ N → ∃ k, step^[k] n < n) :
    ∀ n, 0 < n → n ≤ N → ∃ m, collatzStep^[m] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hN
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    obtain ⟨k, hk⟩ := h n (by omega) hN
    obtain ⟨m, hm⟩ := ih _ hk (iterate_pos hn k) (by omega)
    refine ⟨m + k, ?_⟩
    rw [Function.iterate_add_apply, ← iterate_step_eq k n, hm]

/-- `drops n f x`: one of the first `f` terms of `x, step x, …` is below `n`. -/
def drops (n f x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih x => Nat.blt x n || ih (step x)) f x

theorem exists_of_drops (n : ℕ) : ∀ f x, drops n f x = true → ∃ k, step^[k] x < n
  | 0, _, h => absurd h Bool.false_ne_true
  | f + 1, x, h => by
    change (Nat.blt x n || drops n f (step x)) = true at h
    simp only [Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := exists_of_drops n f _ h
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

theorem chunk_0 : (List.range' 3 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_1 : (List.range' 100003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_2 : (List.range' 200003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_3 : (List.range' 300003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_4 : (List.range' 400003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_5 : (List.range' 500003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_6 : (List.range' 600003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_7 : (List.range' 700003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_8 : (List.range' 800003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel
theorem chunk_9 : (List.range' 900003 25000 4).all (fun n => drops n 300 n) = true := by
  decide +kernel

/-- Even `n ≥ 2` drop in one step, `n ≡ 1 (mod 4)` with `n ≥ 2` in three. -/
theorem drop_of_mod_four {n : ℕ} (h1 : 2 ≤ n) (h : n % 4 ≠ 3) : ∃ k, step^[k] n < n := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · exact ⟨1, by show step n < n; rw [step_of_even h2]; omega⟩
  · have h3 : (3 * n + 1) % 2 = 0 := by omega
    have h4 : (3 * n + 1) / 2 % 2 = 0 := by omega
    exact ⟨3, by
      show step (step (step n)) < n
      rw [step_of_odd h2, step_of_even h3, step_of_even h4]; omega⟩

theorem of_chunk {a m n : ℕ} (h : (List.range' a m 4).all (fun n => drops n 300 n) = true)
    (h1 : a ≤ n) (h2 : n < a + 4 * m) (h3 : n % 4 = a % 4) : drops n 300 n = true :=
  List.all_eq_true.1 h n (List.mem_range'.2 ⟨(n - a) / 4, by omega, by omega⟩)

/-- `drops n 300 n` for every `n ≡ 3 (mod 4)` with `n ≤ 10⁶`. -/
theorem drops_le (n : ℕ) (h : n % 4 = 3) (hN : n ≤ 1000000) : drops n 300 n = true := by
  by_cases c0 : n < 100000
  · exact of_chunk chunk_0 (by omega) (by omega) (by omega)
  by_cases c1 : n < 200000
  · exact of_chunk chunk_1 (by omega) (by omega) (by omega)
  by_cases c2 : n < 300000
  · exact of_chunk chunk_2 (by omega) (by omega) (by omega)
  by_cases c3 : n < 400000
  · exact of_chunk chunk_3 (by omega) (by omega) (by omega)
  by_cases c4 : n < 500000
  · exact of_chunk chunk_4 (by omega) (by omega) (by omega)
  by_cases c5 : n < 600000
  · exact of_chunk chunk_5 (by omega) (by omega) (by omega)
  by_cases c6 : n < 700000
  · exact of_chunk chunk_6 (by omega) (by omega) (by omega)
  by_cases c7 : n < 800000
  · exact of_chunk chunk_7 (by omega) (by omega) (by omega)
  by_cases c8 : n < 900000
  · exact of_chunk chunk_8 (by omega) (by omega) (by omega)
  exact of_chunk chunk_9 (by omega) (by omega) (by omega)

/-- Every `2 ≤ n ≤ 10⁶` has a Collatz iterate below `n`. -/
theorem drop_le (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 1000000) : ∃ k, step^[k] n < n := by
  by_cases h : n % 4 = 3
  · exact exists_of_drops n 300 n (drops_le n h h2)
  · exact drop_of_mod_four h1 h

/-- FC `erdos_1135` (`CollatzConjecture.collatz_conjecture`) with the extra hypothesis
`n ≤ 10⁶`. -/
theorem collatz_le_1000000 (n : ℕ) (hn : n > 0) (hN : n ≤ 1000000) :
    ∃ m, collatzStep^[m] n = 1 :=
  reaches_one_of_drop 1000000 drop_le n hn hN

end ErdosSwarm.Erdos1135Small
