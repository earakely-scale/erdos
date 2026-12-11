import FormalConjectures.ErdosProblems.«403»

/-!
# Erdős Problem 403: `2 ^ m = ∑ aᵢ!` has finitely many solutions (Frankl, Lin)

Lin showed that a sum of distinct factorials that contains `2!` and not `1!` is never divisible
by `2 ^ 255`. We check this with a pruned 2-adic search. The search walks through
`a = 3, 4, …` and adds `a!` or not. A branch with partial sum `r` at `a = j` is cut as soon as
`gcd (j!, 2 ^ 255) ∤ r`: every later factorial is a multiple of `j!`, so the full sum stays
`≢ 0` modulo that gcd, hence modulo `2 ^ 255`. The search has 19,479 nodes. Every branch dies by
`a = 256`, and the kernel runs it (`two_pow_255_not_dvd`).

So `2 ^ m = ∑ a ∈ A, a!` forces `m ≤ 254`. If `1 ∈ A`, the sum is odd. If `1, 2 ∉ A`, then
`3` divides it. Otherwise the search applies. Then every `a ∈ A` has `a! < 2 ^ 255 < 60!`, so
`A ⊆ range 60`.

* `check`, `check_sound`: the fuel-bounded search and its soundness.
* `two_pow_255_not_dvd`: `¬ 2 ^ 255 ∣ 2 + ∑ a ∈ B, a!` for every finite `B ⊆ [3, ∞)`.
* `exp_lt`, `subset_range`: the bounds `m < 255` and `A ⊆ range 60`.
* `erdos_403`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos403

open Finset

/-- The pruned search. With `f = j!`, `check n j f r = true` means that no finite `B ⊆ [j, ∞)`
makes `2 ^ 255` divide `r + ∑ a ∈ B, a!` (see `check_sound`). -/
def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, f, r => r % Nat.gcd f (2 ^ 255) != 0
  | n + 1, j, f, r => r % Nat.gcd f (2 ^ 255) != 0 ||
      (check n (j + 1) ((j + 1) * f) r && check n (j + 1) ((j + 1) * f) (r + f))

/-- The cut: if `gcd (j!, 2 ^ 255) ∤ r`, then no sum of factorials `≥ j!` repairs it. -/
theorem prune {j r : ℕ} (h : ¬ Nat.gcd j.factorial (2 ^ 255) ∣ r) (B : Finset ℕ)
    (hB : ∀ a ∈ B, j ≤ a) : ¬ 2 ^ 255 ∣ r + ∑ a ∈ B, a.factorial := by
  intro hdvd
  have hsum : Nat.gcd j.factorial (2 ^ 255) ∣ ∑ a ∈ B, a.factorial :=
    Finset.dvd_sum fun a ha =>
      (Nat.gcd_dvd_left _ _).trans (Nat.factorial_dvd_factorial (hB a ha))
  exact h ((Nat.dvd_add_left hsum).mp ((Nat.gcd_dvd_right _ _).trans hdvd))

/-- Soundness of `check`. -/
theorem check_sound : ∀ (n j r : ℕ), check n j j.factorial r = true →
    ∀ B : Finset ℕ, (∀ a ∈ B, j ≤ a) → ¬ 2 ^ 255 ∣ r + ∑ a ∈ B, a.factorial := by
  intro n
  induction n with
  | zero =>
    intro j r h B hB
    simp only [check, bne_iff_ne, ne_eq] at h
    exact prune (fun hd => h (Nat.mod_eq_zero_of_dvd hd)) B hB
  | succ n ih =>
    intro j r h B hB
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h0, h1⟩
    · exact prune (fun hd => h (Nat.mod_eq_zero_of_dvd hd)) B hB
    · rw [← Nat.factorial_succ] at h0 h1
      by_cases hj : j ∈ B
      · have hB' : ∀ a ∈ B.erase j, j + 1 ≤ a := fun a ha =>
          lt_of_le_of_ne (hB a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha).symm
        have := ih (j + 1) (r + j.factorial) h1 (B.erase j) hB'
        rwa [add_assoc, Finset.add_sum_erase B _ hj] at this
      · have hB' : ∀ a ∈ B, j + 1 ≤ a := fun a ha =>
          lt_of_le_of_ne (hB a ha) (fun e => hj (e ▸ ha))
        exact ih (j + 1) r h0 B hB'

/-- The kernel runs the search from `a = 3` with partial sum `2 = 2!`. -/
theorem check_three : check 260 3 (Nat.factorial 3) 2 = true := by decide +kernel

/-- **Lin's 2-adic bound.** A sum of distinct factorials containing `2!` and otherwise only
`a!` with `a ≥ 3` is not divisible by `2 ^ 255`. -/
theorem two_pow_255_not_dvd (B : Finset ℕ) (hB : ∀ a ∈ B, 3 ≤ a) :
    ¬ 2 ^ 255 ∣ 2 + ∑ a ∈ B, a.factorial :=
  check_sound 260 3 2 check_three B hB

/-- In a solution of `2 ^ m = ∑ a ∈ A, a!` with all `a > 0`, the exponent is below `255`. -/
theorem exp_lt {m : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (h : 2 ^ m = ∑ a ∈ A, a.factorial) : m < 255 := by
  by_contra hm
  have hdvd : 2 ^ 255 ∣ ∑ a ∈ A, a.factorial :=
    h ▸ pow_dvd_pow 2 (Nat.le_of_not_lt hm)
  by_cases h1 : 1 ∈ A
  · -- the sum is odd
    have heven : 2 ∣ ∑ a ∈ A.erase 1, a.factorial := Finset.dvd_sum fun a ha =>
      Nat.dvd_factorial (by norm_num)
        (lt_of_le_of_ne (hA a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha).symm)
    rw [← Finset.add_sum_erase A _ h1] at hdvd
    have h2 : 2 ∣ 1 + ∑ a ∈ A.erase 1, a.factorial :=
      (Dvd.intro_left (2 ^ 254) (by norm_num)).trans hdvd
    have : 2 ∣ 1 := by simpa [Nat.factorial] using (Nat.dvd_add_left heven).mp h2
    exact absurd this (by norm_num)
  · have hge2 : ∀ a ∈ A, 2 ≤ a := fun a ha =>
      lt_of_le_of_ne (α := ℕ) (hA a ha : 1 ≤ a) (fun e : 1 = a => h1 (e ▸ ha))
    by_cases h2 : 2 ∈ A
    · have hB : ∀ a ∈ A.erase 2, 3 ≤ a := fun a ha =>
        lt_of_le_of_ne (hge2 a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha).symm
      rw [← Finset.add_sum_erase A _ h2] at hdvd
      exact two_pow_255_not_dvd (A.erase 2) hB (by simpa [Nat.factorial] using hdvd)
    · -- every term is a multiple of `3`
      have h3 : 3 ∣ ∑ a ∈ A, a.factorial := Finset.dvd_sum fun a ha =>
        Nat.dvd_factorial (by norm_num)
          (lt_of_le_of_ne (α := ℕ) (hge2 a ha) (fun e : 2 = a => h2 (e ▸ ha)))
      rw [← h] at h3
      exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by norm_num)

/-- `2 ^ 255 < 60!`. -/
theorem two_pow_255_lt : 2 ^ 255 < Nat.factorial 60 := by norm_num [Nat.factorial]

/-- In a solution, every `a ∈ A` is below `60`. -/
theorem subset_range {m : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (h : 2 ^ m = ∑ a ∈ A, a.factorial) : A ⊆ range 60 := by
  intro a ha
  rw [Finset.mem_range]
  by_contra hlt
  have h1 : a.factorial ≤ 2 ^ m :=
    h ▸ Finset.single_le_sum (fun b _ => Nat.zero_le b.factorial) ha
  have h2 : 2 ^ m < 2 ^ 255 := Nat.pow_lt_pow_right (by norm_num) (exp_lt hA h)
  have h3 : Nat.factorial 60 ≤ a.factorial := Nat.factorial_le (Nat.le_of_not_lt hlt)
  exact absurd (lt_trans two_pow_255_lt (lt_of_le_of_lt (h3.trans h1) h2)) (lt_irrefl _)

/-- A set of pairs with `p.1 < M` and `p.2 ⊆ range N` is finite. -/
theorem finite_of_bounds (S : Set (ℕ × Finset ℕ)) (M N : ℕ)
    (h : ∀ p ∈ S, p.1 < M ∧ p.2 ⊆ range N) : S.Finite := by
  refine Set.Finite.subset (Finset.finite_toSet ((range M) ×ˢ (range N).powerset)) ?_
  intro p hp
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_powerset]
  exact h p hp

/-- **Erdős #403** (Frankl, Lin). `2 ^ m = ∑ a ∈ A, a!` has only finitely many solutions. -/
theorem erdos_403 : type_of% @_root_.Erdos403.erdos_403 :=
  finite_of_bounds _ 255 60 fun _ hp => ⟨exp_lt hp.1 hp.2, subset_range hp.1 hp.2⟩

end ErdosSwarm.Erdos403
