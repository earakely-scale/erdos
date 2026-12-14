import FormalConjectures.ErdosProblems.«373»

/-!
# Erdős Problem 373, Surányi's variant, for `n ≤ 10000`

Formal Conjectures states Surányi's conjecture (`erdos_373.variants.suranyi`, research open):
the only solution of `n ! = a ! * b !` with `1 < n`, `1 < a`, `1 < b`, `b ≤ a` and `a + 1 ≠ n` is
`(10, 7, 6)`. This file proves the conjecture for `n ≤ 10000`
(`erdos_373_suranyi_inter_le_10000`, a statement about the FC set itself). It also proves that FC
is equivalent to "no solution with `n > 10000`" (`erdos_373_suranyi_iff_gt_10000`). It does not
cover `n > 10000`.

Method:
* A solution has `a + 2 ≤ n` (`b ! ≥ 2` gives `a < n`, and `a + 1 ≠ n`).
* If `a + 1 ≤ a' + 1 ≤ n` with `a' + 1` prime and `b ≤ a`, then `a' + 1` divides `n !` but neither
  `a !` nor `b !`, so there is no solution at `a` (`no_sol_of_prime`).
* `scanDown n f a Q` walks `a = n - 2, n - 3, …` with `Q = n ! / a !` (so `a ! * Q = n !`). It
  stops with `true` once `a < 2` or `a + 1` is prime (trial division, `isPrimeTD`). Otherwise
  `bLoop` checks every `b` with `b ! ≤ Q`: `b ! ≠ Q` unless `(n, a, b) = (10, 7, 6)`.
* `checkRange lo len` runs the scan for `lo ≤ n < lo + len`. Four chunks cover `2 ≤ n ≤ 10000`;
  each is checked by `decide +kernel`.

No `native_decide`.
-/

namespace ErdosSwarm.Erdos373Suranyi

open scoped Nat

/-- Trial division by `d, d + 1, …` while `d * d ≤ p` (with fuel). -/
def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else p % d != 0 && tdLoop p f (d + 1)

/-- `2 ≤ p` and no `d` with `2 ≤ d` and `d * d ≤ p` divides `p`. -/
def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p p 2

theorem tdLoop_sound (p : ℕ) : ∀ (f d : ℕ), tdLoop p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → p % m ≠ 0
  | 0, d, h => by simp [tdLoop] at h
  | f + 1, d, h => by
    intro m hdm hm
    simp only [tdLoop] at h
    split_ifs at h with hp
    · have := Nat.mul_le_mul hdm hdm; omega
    · rw [Bool.and_eq_true, bne_iff_ne] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h.1
      · exact tdLoop_sound p f (d + 1) h.2 m hlt hm

theorem prime_of_isPrimeTD {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  rw [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hl⟩ := h
  by_contra hp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hp
  rw [sq] at hsq
  exact tdLoop_sound p p 2 hl p.minFac hm2 hsq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- A prime `p` with `a' < p ≤ n` rules out `a' ! * b ! = n !` for every `b ≤ a'`. -/
theorem no_sol_of_prime {n a' b p : ℕ} (hp : p.Prime) (ha : a' < p) (hpn : p ≤ n) (hb : b ≤ a')
    (h : a' ! * b ! = n !) : False := by
  have hdvd : p ∣ a' ! * b ! := h ▸ (hp.dvd_factorial).2 hpn
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
  · have := (hp.dvd_factorial).1 h1; omega
  · have := (hp.dvd_factorial).1 h1; omega

/-- For `b, b + 1, …` while `b ! ≤ Q` (with fuel, `fb = b !`): `b ! ≠ Q` unless
`(n, a, b) = (10, 7, 6)`. -/
def bLoop (n a Q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, b, fb =>
    if Q < fb then true
    else (fb != Q || (n == 10 && a == 7 && b == 6)) && bLoop n a Q f (b + 1) (fb * (b + 1))

theorem bLoop_sound (n a Q : ℕ) : ∀ (f b : ℕ), bLoop n a Q f b (b !) = true →
    ∀ c, b ≤ c → c ! = Q → n = 10 ∧ a = 7 ∧ c = 6
  | 0, b, h => by simp [bLoop] at h
  | f + 1, b, h => by
    intro c hbc hc
    simp only [bLoop] at h
    split_ifs at h with hQ
    · have := Nat.factorial_le hbc; omega
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
      · have h1 := h.1
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | ⟨⟨h1, h2⟩, h3⟩
        · exact absurd hc h1
        · exact ⟨h1, h2, h3⟩
      · have hf : b ! * (b + 1) = (b + 1) ! := by rw [Nat.factorial_succ, Nat.mul_comm]
        rw [hf] at h
        exact bLoop_sound n a Q f (b + 1) h.2 c hlt hc

/-- Walk `a` downward with `Q = n ! / a !`, stopping once `a < 2` or `a + 1` is prime. -/
def scanDown (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, a, Q =>
    if a < 2 then true
    else if isPrimeTD (a + 1) then true
    else bLoop n a Q (n + 2) 2 2 && scanDown n f (a - 1) (Q * a)

theorem scanDown_sound (n : ℕ) : ∀ (f a Q : ℕ), scanDown n f a Q = true → a ! * Q = n ! →
    a < n → ∀ a', 2 ≤ a' → a' ≤ a → ∀ b, 2 ≤ b → b ≤ a' → a' ! * b ! = n ! →
      n = 10 ∧ a' = 7 ∧ b = 6
  | 0, a, Q, h => by simp [scanDown] at h
  | f + 1, a, Q, h => by
    intro hQ han a' ha'2 ha' b hb2 hb hsol
    simp only [scanDown] at h
    split_ifs at h with ha2 hpr
    · omega
    · exact (no_sol_of_prime (prime_of_isPrimeTD hpr) (by omega) (by omega) hb hsol).elim
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le ha' with rfl | hlt
      · have hbQ : b ! = Q := by
          have hpos : 0 < a' ! := Nat.factorial_pos a'
          have : a' ! * b ! = a' ! * Q := hsol.trans hQ.symm
          exact Nat.eq_of_mul_eq_mul_left hpos this
        have h2 : (2 : ℕ) ! = 2 := rfl
        exact bLoop_sound n a' Q (n + 2) 2 (h2 ▸ h.1) b hb2 hbQ
      · have hQ' : (a - 1) ! * (Q * a) = n ! := by
          obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
          rw [Nat.add_sub_cancel, ← hQ, Nat.factorial_succ]
          ring
        exact scanDown_sound n f (a - 1) (Q * a) h.2 hQ' (by omega) a' ha'2 (by omega) b hb2 hb
          hsol

/-- `scanDown n n (n - 2) (n * (n - 1))` for every `n` with `lo ≤ n < lo + len`. -/
def checkRange (lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun n => scanDown n n (n - 2) (n * (n - 1)))

theorem checkRange_sound {lo len : ℕ} (h : checkRange lo len = true) {n a b : ℕ}
    (hlo : lo ≤ n) (hn : n < lo + len) (h2n : 2 ≤ n) (ha : 2 ≤ a) (han : a + 2 ≤ n) (hb : 2 ≤ b)
    (hba : b ≤ a) (hsol : a ! * b ! = n !) : n = 10 ∧ a = 7 ∧ b = 6 := by
  rw [checkRange, List.all_eq_true] at h
  have h1 := h n (List.mem_range'_1.2 ⟨hlo, hn⟩)
  have hQ : (n - 2) ! * (n * (n - 1)) = n ! := by
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    ring
  exact scanDown_sound n n (n - 2) (n * (n - 1)) h1 hQ (by omega) a ha (by omega) b hb hba hsol

theorem chunk_0 : checkRange 2 2500 = true := by decide +kernel
theorem chunk_1 : checkRange 2502 2500 = true := by decide +kernel
theorem chunk_2 : checkRange 5002 2500 = true := by decide +kernel
theorem chunk_3 : checkRange 7502 2499 = true := by decide +kernel

theorem sol_le_10000 {n a b : ℕ} (hn : n ≤ 10000) (h2n : 2 ≤ n) (ha : 2 ≤ a) (han : a + 2 ≤ n)
    (hb : 2 ≤ b) (hba : b ≤ a) (hsol : a ! * b ! = n !) : n = 10 ∧ a = 7 ∧ b = 6 := by
  rcases Nat.lt_or_ge n 2502 with h1 | h1
  · exact checkRange_sound chunk_0 h2n h1 h2n ha han hb hba hsol
  rcases Nat.lt_or_ge n 5002 with h2 | h2
  · exact checkRange_sound chunk_1 h1 h2 h2n ha han hb hba hsol
  rcases Nat.lt_or_ge n 7502 with h3 | h3
  · exact checkRange_sound chunk_2 h2 h3 h2n ha han hb hba hsol
  · exact checkRange_sound chunk_3 h3 (by omega) h2n ha han hb hba hsol

/-- A solution has `a + 2 ≤ n`. -/
theorem add_two_le {n a b : ℕ} (h : n ! = a ! * b !) (hb : 1 < b) (hna : a + 1 ≠ n) :
    a + 2 ≤ n := by
  by_contra hlt
  have hle : n ≤ a := by omega
  have h1 : n ! ≤ a ! := Nat.factorial_le hle
  have h2 : 2 ≤ b ! := by
    have := Nat.factorial_le (show 2 ≤ b by omega)
    simpa using this
  have h3 : 0 < a ! := Nat.factorial_pos a
  nlinarith

/-- The FC set of `erdos_373.variants.suranyi`, restricted to `n ≤ 10000`, is `{(10, 7, 6)}`. -/
theorem erdos_373_suranyi_inter_le_10000 :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ∩
        {x | x.1 ≤ 10000} = {(10, 7, 6)} := by
  ext ⟨n, a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h, hn, ha, hb, hba, hna⟩, hle⟩
    exact sol_le_10000 hle (by omega) (by omega) (add_two_le h hb hna) (by omega) hba h.symm
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    decide

/-- So FC `erdos_373.variants.suranyi` is equivalent to "no solution with `n > 10000`". -/
theorem erdos_373_suranyi_iff_gt_10000 :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
        = {(10, 7, 6)} ↔
      {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ∩
        {x | 10000 < x.1} = ∅ := by
  set S := {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧
    a + 1 ≠ n}
  have hsmall : S ∩ {x | x.1 ≤ 10000} = {(10, 7, 6)} := erdos_373_suranyi_inter_le_10000
  constructor
  · intro h
    rw [h]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    norm_num
  · intro h
    rw [← hsmall]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨hx, ?_⟩
      by_contra hgt
      have : x ∈ S ∩ {x | 10000 < x.1} := ⟨hx, show 10000 < x.1 by omega⟩
      rw [h] at this
      exact this
    · exact fun hx => hx.1

end ErdosSwarm.Erdos373Suranyi
