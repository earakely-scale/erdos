import FormalConjectures.ErdosProblems.«1056»

/-!
# Erdős Problem 1056 for `k ≤ 11`

Formal Conjectures' `Erdos1056.erdos_1056` (FC `1056.lean`, line 44, `research open`) asks
whether for every `k ≥ 2` there are a prime `p` and `k` consecutive intervals
`[b₀, b₁), [b₁, b₂), …, [b_{k-1}, b_k)` whose products are all `≡ 1 (mod p)`.
This file proves it for `2 ≤ k ≤ 11` (`erdos_1056_of_le_eleven`), with the single prime
`p = 52163` and the twelve boundaries

`2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162`.

For `k < 11` the first `k + 1` boundaries work. Every interval has at least two elements, so
none of them is the trivial interval `{1}`. Equivalently, `q! mod 52163` takes the value `1` at the
twelve points `q = b - 1`.

**Method.** `intervalCheck p n l 1` multiplies `n, n + 1, …, n + l - 1` one factor at a time,
reducing mod `p` after each one, and checks that the result is `1`. `intervalCheck_spec` turns a
successful run into the congruence for `∏ m ∈ Ico n (n + l), m`. `check_52163` runs it on all
eleven intervals with `decide +kernel` (about 52000 steps).

The statement for all `k` is open, so this is a **partial result** of `erdos_1056`, and there is
no `Results` entry.
-/

namespace ErdosSwarm.Erdos1056Small

open Finset Nat Erdos1056

/-- `intervalCheck p n l acc` multiplies `acc` by `n, n + 1, …, n + l - 1`, reducing mod `p`
after each factor, and checks that the result is `1`. The `acc != 0` test is always true in the
runs below. It makes the kernel evaluate `acc` at every step. -/
def intervalCheck (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, acc => acc == 1
  | n, l + 1, acc => acc != 0 && intervalCheck p (n + 1) l (acc * n % p)

/-- What a successful `intervalCheck` run proves. -/
theorem intervalCheck_spec (p : ℕ) :
    ∀ l n acc, intervalCheck p n l acc = true → acc * ∏ m ∈ Ico n (n + l), m ≡ 1 [MOD p]
  | 0, n, acc, h => by
    simp only [intervalCheck, beq_iff_eq] at h
    simp [h, Nat.ModEq.refl]
  | l + 1, n, acc, h => by
    simp only [intervalCheck, Bool.and_eq_true] at h
    have ih := intervalCheck_spec p l (n + 1) (acc * n % p) h.2
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), ← Nat.mul_assoc]
    have e : n + 1 + l = n + (l + 1) := by omega
    rw [e] at ih
    exact ((Nat.mod_modEq (acc * n) p).mul_right _).symm.trans ih

/-- The twelve boundaries for `p = 52163`. -/
def bd : ℕ → ℕ := fun j => [2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736,
  44872, 52162].getD j 0

/-- The kernel check: the boundaries increase and every interval passes `intervalCheck`. -/
theorem check_52163 :
    ∀ j < 11, bd j < bd (j + 1) ∧ intervalCheck 52163 (bd j) (bd (j + 1) - bd j) 1 = true := by
  decide +kernel

/-- Each of the eleven intervals `[bd j, bd (j + 1))` has product `≡ 1 (mod 52163)`. -/
theorem prod_bd_modEq {j : ℕ} (hj : j < 11) :
    ∏ m ∈ Ico (bd j) (bd (j + 1)), m ≡ 1 [MOD 52163] := by
  obtain ⟨hlt, hc⟩ := check_52163 j hj
  have h := intervalCheck_spec 52163 _ _ _ hc
  rwa [Nat.add_sub_cancel' hlt.le, Nat.one_mul] at h

theorem prime_52163 : Nat.Prime 52163 := by norm_num

/-- FC's `Erdos1056.erdos_1056` for `k ≤ 11`, with `p = 52163`. This is a partial result of a
research-open statement. -/
theorem erdos_1056_of_le_eleven :
    ∀ k ≥ 2, k ≤ 11 → ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ)
      (_ : StrictMono boundaries), AllModProdEqualsOne p boundaries := by
  intro k _ hk
  refine ⟨52163, prime_52163, fun i => bd i, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    simpa using (check_52163 i (by omega)).1
  · intro i
    have hv : ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = i + 1 := by
      rw [Fin.val_add_one_of_lt (by simp [Fin.lt_last_iff_ne_last, Fin.castSucc_ne_last])]
      simp
    simp only [hv, Fin.val_castSucc]
    exact prod_bd_modEq (by omega)

end ErdosSwarm.Erdos1056Small
