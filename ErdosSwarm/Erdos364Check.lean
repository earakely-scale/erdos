import FormalConjectures.ErdosProblems.«364»

/-!
# Erdős Problem 364 for small `n`: the checker

FC `erdos_364` (research open) says that no three consecutive integers are all powerful.
This module has the test and its soundness; `Erdos364BlocksA/B` run it in the kernel and
`Erdos364Small` puts the result together for `n ≤ 1000000`.

* `not_powerful_of_exact`: if a prime `p` divides `m` exactly once, `m` is not powerful.
* `mod_36`: if `n`, `n + 1`, `n + 2` are all powerful, then `n % 36 ∈ {7, 27, 35}`.
* `ph1 n ps`: a prime `5 ≤ p ≤ 997` divides `n`, `n + 1` or `n + 2` exactly once
  (`p` checked prime by trial division).
* `ph2 n s k`: some `s ≤ t < s + k` divides `m ∈ {n, n + 1, n + 2}` with `q = m / t` a prime
  (trial division) dividing `m` exactly once. This finds a large prime that divides `m` once.
* `good n = ph1 n ps || ph2 n 1 2000`, and `good36 q` tests `36 q + 7`, `36 q + 27`, `36 q + 35`.
-/

namespace ErdosSwarm.Erdos364Check

open Nat

/-- `Bool.rec` as an `if`. -/
theorem brec_eq {α : Sort*} (x y : α) (b : Bool) :
    (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl

/-- `pf n d k`: no `x` with `d ≤ x` and `x² ≤ n` divides `n` (fuel `k`; out of fuel gives
`false`). -/
noncomputable def pf (n d k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => Bool.rec (Bool.rec (ih (d + 1)) false (Nat.beq (n % d) 0)) true
      (Nat.blt n (d * d))) k d

theorem pf_succ (n d k : ℕ) : pf n d (k + 1) = if n < d * d then true else
    (if n % d = 0 then false else pf n (d + 1) k) := by
  show Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (pf n (d + 1) k) false (Nat.beq (n % d) 0)) true
    (Nat.blt n (d * d)) = _
  simp only [brec_eq, Nat.blt_eq, Nat.beq_eq]

theorem pf_sound (n : ℕ) : ∀ k d, pf n d k = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro k
  induction k with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro d h m hdm hmn hdvd
    rw [pf_succ] at h
    by_cases hd : n < d * d
    · exact absurd (lt_of_lt_of_le hd (Nat.mul_le_mul hdm hdm)) (by omega)
    · rw [if_neg hd] at h
      by_cases hm : n % d = 0
      · rw [if_pos hm] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg hm] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact hm (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hmn hdvd

/-- Trial division up to `√n`. -/
noncomputable def isP (n : ℕ) : Bool := Nat.ble 2 n && pf n 2 n

theorem prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => pf_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hms)⟩

/-- `ex p m`: `p` is prime (by trial division) and divides `m` exactly once. -/
noncomputable def ex (p m : ℕ) : Bool :=
  Nat.beq (m % p) 0 && !Nat.beq (m / p % p) 0 && isP p

/-- A prime that divides `m` exactly once shows that `m` is not powerful. -/
theorem not_powerful_of_exact {p m : ℕ} (hp : p.Prime) (h1 : p ∣ m) (h2 : ¬ p ^ 2 ∣ m) :
    ¬ Powerful m := by
  intro hpow
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h2 (dvd_zero _)
  exact h2 (hpow p (Nat.mem_primeFactors.2 ⟨hp, h1, hm0⟩))

theorem not_powerful_of_ex {p m : ℕ} (h : ex p m = true) : ¬ Powerful m := by
  simp only [ex, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hdvd, hsq⟩, hp⟩ := h
  have hp := prime_of_isP hp
  refine not_powerful_of_exact hp (Nat.dvd_of_mod_eq_zero hdvd) ?_
  rintro ⟨c, hc⟩
  have h0 : m / p % p = 0 := by
    rw [hc, pow_two, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_mod_right]
  rw [h0] at hsq
  exact absurd hsq (by decide)

/-- If `n`, `n + 1`, `n + 2` are all powerful, then `n % 36` is `7`, `27` or `35`: none of them
is `2 mod 4`, and the multiple of `3` among them is a multiple of `9`. -/
theorem mod_36 {n : ℕ} (h : Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) :
    n % 36 = 7 ∨ n % 36 = 27 ∨ n % 36 = 35 := by
  have key : ∀ m, Powerful m → m % 4 ≠ 2 ∧ m % 9 ≠ 3 ∧ m % 9 ≠ 6 := by
    intro m hm
    refine ⟨fun h4 => ?_, fun h9 => ?_, fun h9 => ?_⟩
    · exact not_powerful_of_exact Nat.prime_two (by omega) (by norm_num; omega) hm
    · exact not_powerful_of_exact Nat.prime_three (by omega) (by norm_num; omega) hm
    · exact not_powerful_of_exact Nat.prime_three (by omega) (by norm_num; omega) hm
  have h0 := key _ h.1
  have h1 := key _ h.2.1
  have h2 := key _ h.2.2
  omega

/-- The primes from `5` to `997` (primality is not assumed: `ex` tests it). -/
def ps : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
   433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
   563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
   673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
   811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
   941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- Phase 1: some `p` in the list divides `n`, `n + 1` or `n + 2` exactly once. -/
noncomputable def ph1 (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => ex p n || ex p (n + 1) || ex p (n + 2) || ih) l

theorem ph1_sound (n : ℕ) : ∀ l, ph1 n l = true →
    ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) := by
  intro l
  induction l with
  | nil => intro h; exact absurd h Bool.false_ne_true
  | cons p l ih =>
    intro h ⟨h0, h1, h2⟩
    change (ex p n || ex p (n + 1) || ex p (n + 2) || ph1 n l) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact not_powerful_of_ex h h0
    · exact not_powerful_of_ex h h1
    · exact not_powerful_of_ex h h2
    · exact ih h ⟨h0, h1, h2⟩

/-- `cof m s`: `s ∣ m` and `m / s` is a prime dividing `m` exactly once. -/
noncomputable def cof (m s : ℕ) : Bool := Nat.beq (m % s) 0 && ex (m / s) m

/-- Phase 2: some `s ≤ t < s + k` is such a cofactor of `n`, `n + 1` or `n + 2`. -/
noncomputable def ph2 (n s k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih s => cof n s || cof (n + 1) s || cof (n + 2) s || ih (s + 1)) k s

theorem ph2_sound (n : ℕ) : ∀ k s, ph2 n s k = true →
    ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) := by
  intro k
  induction k with
  | zero => intro s h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro s h ⟨h0, h1, h2⟩
    change (cof n s || cof (n + 1) s || cof (n + 2) s || ph2 n (s + 1) k) = true at h
    simp only [cof, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | h
    · exact not_powerful_of_ex h h0
    · exact not_powerful_of_ex h h1
    · exact not_powerful_of_ex h h2
    · exact ih (s + 1) h ⟨h0, h1, h2⟩

/-- The combined test for the triple `n, n + 1, n + 2`. -/
noncomputable def good (n : ℕ) : Bool := ph1 n ps || ph2 n 1 2000

theorem good_sound {n : ℕ} (h : good n = true) :
    ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ph1_sound n ps h
  · exact ph2_sound n 2000 1 h

/-- The three residue classes mod `36` left by `mod_36`, at `36 q + r`. -/
noncomputable def good36 (q : ℕ) : Bool :=
  good (36 * q + 7) && good (36 * q + 27) && good (36 * q + 35)

/-- One kernel block gives `good36` at every `q` in its range. -/
theorem of_block {a k q : ℕ} (h : (List.range' a k).all good36 = true) (h1 : a ≤ q)
    (h2 : q < a + k) : good36 q = true := by
  rw [List.all_eq_true] at h
  exact h q (List.mem_range'_1.2 ⟨h1, h2⟩)

end ErdosSwarm.Erdos364Check
