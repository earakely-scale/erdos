import FormalConjectures.ErdosProblems.«366»

/-!
# Erdős Problem 366 for small `n`: the checker

FC `erdos_366` (research open) asks for an `n > 0` with `n` 2-full and `n + 1` 3-full.
This module has the test and its soundness; `Erdos366Small` runs it in the kernel and puts the
result together for `n ≤ 1000000`.

* `not_full_of`: if a prime `p` divides `m ≠ 0` but `p ^ k` does not, `m` is not `k`-full.
* `mod_216`: if `n > 0` is 2-full and `n + 1` is 3-full, then `n % 216` lies in the list `rs`
  (39 residues): `n` is not `2 mod 4` nor `3, 6 mod 9`, `n + 1` is not `2, 4, 6 mod 8`, and if
  `3 ∣ n + 1` then `27 ∣ n + 1`.
* `dvd_P20`: a 3-full `m` with `0 < m ≤ 1000001` divides `P ^ 20`, where `P` is the product of
  the primes below `100` (each prime factor `p` has `p ^ 3 ≤ m`, so `p ≤ 100`, and its exponent
  is below `20` since `m < 2 ^ 20`).
* `good n`: `P ^ 20 % (n + 1) ≠ 0` (so `n + 1` is not 3-full), or a prime `5 ≤ p ≤ 997` from the
  list `ps` divides `n` exactly once or divides `n + 1` with `p ^ 3 ∤ n + 1` (phase 1), or a
  cofactor `s ≤ 2000` of `n` or `n + 1` leaves such a prime `m / s` (phase 2). Primality is
  checked by trial division, so `ps` is not trusted.
-/

namespace ErdosSwarm.Erdos366Check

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

/-- A prime that divides `m` while `p ^ k` does not shows that `m` is not `k`-full. -/
theorem not_full_of {k p m : ℕ} (hp : p.Prime) (h1 : p ∣ m) (h2 : ¬ p ^ k ∣ m) :
    ¬ (k).Full m := by
  intro hfull
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h2 (dvd_zero _)
  exact h2 (hfull p (Nat.mem_primeFactors.2 ⟨hp, h1, hm0⟩))

/-- `ex1 p m`: `p` is prime (by trial division) and divides `m` exactly once. -/
noncomputable def ex1 (p m : ℕ) : Bool :=
  Nat.beq (m % p) 0 && !Nat.beq (m / p % p) 0 && isP p

/-- `ex3 p m`: `p` is prime (by trial division), `p ∣ m` and `p ^ 3 ∤ m`. -/
noncomputable def ex3 (p m : ℕ) : Bool :=
  Nat.beq (m % p) 0 && !(Nat.beq (m / p % p) 0 && Nat.beq (m / p / p % p) 0) && isP p

theorem not_two_full_of_ex1 {p m : ℕ} (h : ex1 p m = true) : ¬ (2).Full m := by
  simp only [ex1, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hdvd, hsq⟩, hp⟩ := h
  have hp := prime_of_isP hp
  refine not_full_of hp (Nat.dvd_of_mod_eq_zero hdvd) ?_
  rintro ⟨c, hc⟩
  have h0 : m / p % p = 0 := by
    rw [hc, pow_two, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_mod_right]
  rw [h0] at hsq
  exact absurd hsq (by decide)

theorem not_three_full_of_ex3 {p m : ℕ} (h : ex3 p m = true) : ¬ (3).Full m := by
  simp only [ex3, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hdvd, hcube⟩, hp⟩ := h
  have hp := prime_of_isP hp
  refine not_full_of hp (Nat.dvd_of_mod_eq_zero hdvd) ?_
  rintro ⟨c, hc⟩
  have e1 : m / p = p * (p * c) := by
    rw [hc, show p ^ 3 * c = p * (p * (p * c)) by ring]
    exact Nat.mul_div_cancel_left _ hp.pos
  have e2 : m / p / p = p * c := by
    rw [e1]
    exact Nat.mul_div_cancel_left _ hp.pos
  have h0 : ((m / p % p).beq 0 && (m / p / p % p).beq 0) = true := by
    rw [e2, e1, Nat.mul_mod_right, Nat.mul_mod_right]
    rfl
  rw [h0] at hcube
  exact absurd hcube (by decide)

/-- The residues mod `216` left by `mod_216`. -/
def rs : List ℕ :=
  [0, 4, 7, 16, 28, 31, 36, 40, 52, 55, 63, 64, 72, 76, 79, 80, 88, 100, 103, 108, 112, 124, 127,
   135, 136, 144, 148, 151, 160, 172, 175, 180, 184, 188, 196, 199, 207, 208, 215]

theorem rs_complete : ∀ r < 216, (r % 4 != 2 && r % 9 != 3 && r % 9 != 6 && (r + 1) % 8 != 2 &&
    (r + 1) % 8 != 4 && (r + 1) % 8 != 6 && ((r + 1) % 3 != 0 || (r + 1) % 27 == 0)) = true →
    rs.contains r = true := by
  decide +kernel

/-- If `n` is 2-full and `n + 1` is 3-full, then `n % 216 ∈ rs`. -/
theorem mod_216 {n : ℕ} (h2 : (2).Full n) (h3 : (3).Full (n + 1)) : n % 216 ∈ rs := by
  have a1 : n % 4 ≠ 2 := fun h =>
    not_full_of Nat.prime_two (by omega) (by norm_num; omega) h2
  have a2 : n % 9 ≠ 3 := fun h =>
    not_full_of Nat.prime_three (by omega) (by norm_num; omega) h2
  have a3 : n % 9 ≠ 6 := fun h =>
    not_full_of Nat.prime_three (by omega) (by norm_num; omega) h2
  have b1 : (n + 1) % 8 ≠ 2 := fun h =>
    not_full_of Nat.prime_two (by omega) (by norm_num; omega) h3
  have b2 : (n + 1) % 8 ≠ 4 := fun h =>
    not_full_of Nat.prime_two (by omega) (by norm_num; omega) h3
  have b3 : (n + 1) % 8 ≠ 6 := fun h =>
    not_full_of Nat.prime_two (by omega) (by norm_num; omega) h3
  have b4 : (n + 1) % 3 ≠ 0 ∨ (n + 1) % 27 = 0 := by
    by_cases h : (n + 1) % 3 = 0
    · by_cases h' : (n + 1) % 27 = 0
      · exact Or.inr h'
      · exact absurd h3 (not_full_of Nat.prime_three (by omega) (by norm_num; omega))
    · exact Or.inl h
  have e4 : n % 216 % 4 = n % 4 := by omega
  have e9 : n % 216 % 9 = n % 9 := by omega
  have e8 : (n % 216 + 1) % 8 = (n + 1) % 8 := by omega
  have e3 : (n % 216 + 1) % 3 = (n + 1) % 3 := by omega
  have e27 : (n % 216 + 1) % 27 = (n + 1) % 27 := by omega
  have hc := rs_complete (n % 216) (Nat.mod_lt _ (by norm_num)) (by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, e4, e9, e8, e3,
      e27]
    exact ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩, b4⟩)
  simpa using hc

/-- The product of the primes below `100`. -/
def P : ℕ := 2305567963945518424753102147331756070

theorem P_eq : P = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 *
    59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 := by
  rfl

/-- Every `2 ≤ d ≤ 100` shares a factor with `P`. -/
theorem gcd_P : ∀ d < 101, 2 ≤ d → Nat.gcd d P ≠ 1 := by
  decide +kernel

theorem prime_dvd_P {p : ℕ} (hp : p.Prime) (h : p ≤ 100) : p ∣ P := by
  by_contra hn
  exact gcd_P p (by omega) hp.two_le ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)

/-- A 3-full `m` with `0 < m ≤ 1000001` divides `P ^ 20`. -/
theorem dvd_P20 {m : ℕ} (hm0 : m ≠ 0) (hm : m ≤ 1000001) (h3 : (3).Full m) : m ∣ P ^ 20 := by
  have hP0 : P ^ 20 ≠ 0 := pow_ne_zero _ (by decide)
  rw [← Nat.factorization_le_iff_dvd hm0 hP0, Finsupp.le_def]
  intro p
  by_cases hpm : p ∈ m.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hpm
    have h3p : p ^ 3 ≤ m := Nat.le_of_dvd (by omega) (h3 p hpm)
    have hp100 : p ≤ 100 := by
      by_contra hlt
      have : 101 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hPf : 1 ≤ P.factorization p :=
      (hp.dvd_iff_one_le_factorization (by decide)).1 (prime_dvd_P hp hp100)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hlt : m.factorization p < 20 := by
      by_contra hge
      have e1 : p ^ 20 ≤ p ^ m.factorization p := Nat.pow_le_pow_right hp.pos (by omega)
      have e2 : 2 ^ 20 ≤ p ^ 20 := Nat.pow_le_pow_left hp.two_le 20
      have e3 : p ^ m.factorization p ≤ m := Nat.ordProj_le p hm0
      omega
    nlinarith
  · rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])]
    exact Nat.zero_le _

/-- The primes from `5` to `997` (primality is not assumed: `ex1` and `ex3` test it). -/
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

/-- Phase 1: some `p` in the list divides `n` exactly once, or divides `n + 1` with
`p ^ 3 ∤ n + 1`. -/
noncomputable def ph1 (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ ih => ex1 p n || ex3 p (n + 1) || ih) l

theorem ph1_sound (n : ℕ) : ∀ l, ph1 n l = true → ¬ ((2).Full n ∧ (3).Full (n + 1)) := by
  intro l
  induction l with
  | nil => intro h; exact absurd h Bool.false_ne_true
  | cons p l ih =>
    intro h ⟨h2, h3⟩
    change (ex1 p n || ex3 p (n + 1) || ph1 n l) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact not_two_full_of_ex1 h h2
    · exact not_three_full_of_ex3 h h3
    · exact ih h ⟨h2, h3⟩

/-- Phase 2: some `s ≤ t < s + k` divides `n` with `n / t` a prime dividing `n` exactly once,
or divides `n + 1` with `q = (n + 1) / t` a prime and `q ^ 3 ∤ n + 1`. -/
noncomputable def ph2 (n s k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih s => (Nat.beq (n % s) 0 && ex1 (n / s) n) ||
      (Nat.beq ((n + 1) % s) 0 && ex3 ((n + 1) / s) (n + 1)) || ih (s + 1)) k s

theorem ph2_sound (n : ℕ) : ∀ k s, ph2 n s k = true → ¬ ((2).Full n ∧ (3).Full (n + 1)) := by
  intro k
  induction k with
  | zero => intro s h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro s h ⟨h2, h3⟩
    change ((Nat.beq (n % s) 0 && ex1 (n / s) n) ||
      (Nat.beq ((n + 1) % s) 0 && ex3 ((n + 1) / s) (n + 1)) || ph2 n (s + 1) k) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨_, h⟩ | ⟨_, h⟩) | h
    · exact not_two_full_of_ex1 h h2
    · exact not_three_full_of_ex3 h h3
    · exact ih (s + 1) h ⟨h2, h3⟩

/-- The combined test for the pair `n, n + 1`. -/
noncomputable def good (n : ℕ) : Bool :=
  !Nat.beq (P ^ 20 % (n + 1)) 0 || ph1 n ps || ph2 n 1 2000

theorem good_sound {n : ℕ} (hn : n ≤ 1000000) (h : good n = true) :
    ¬ ((2).Full n ∧ (3).Full (n + 1)) := by
  simp only [good, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · rintro ⟨_, h3⟩
    exact Nat.ne_of_beq_eq_false h (Nat.mod_eq_zero_of_dvd (dvd_P20 (by omega) (by omega) h3))
  · exact ph1_sound n ps h
  · exact ph2_sound n 2000 1 h

/-- The residues `rs` at `216 q + r` (`n = 0` is skipped: `erdos_366` asks for `n > 0`). -/
noncomputable def good216 (q : ℕ) : Bool :=
  rs.all fun r => Nat.beq (216 * q + r) 0 || good (216 * q + r)

/-- One kernel block gives `good216` at every `q` in its range. -/
theorem of_block {a k q : ℕ} (h : (List.range' a k).all good216 = true) (h1 : a ≤ q)
    (h2 : q < a + k) : good216 q = true := by
  rw [List.all_eq_true] at h
  exact h q (List.mem_range'_1.2 ⟨h1, h2⟩)

end ErdosSwarm.Erdos366Check
