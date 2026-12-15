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
* If `p` is prime, `a < p ≤ n` and `b ≤ a`, then `p` divides `n !` but neither `a !` nor `b !`,
  so there is no solution at `a` (`no_sol_of_prime`). So for `n` with a prime `p < n`, only
  `p ≤ a ≤ n - 2` need checking.
* `scanB n p` walks `a = n - 2, …, p` with `Q = n ! / a !`. It carries `b` and `b !` with
  `c ! < Q` for every `c < b`; since `Q` only grows, `b` only moves up. At each `a`, `b` first
  advances while `b ! < Q`, then `b ! ≠ Q` is checked unless `(n, a, b) = (10, 7, 6)`.
* `walk` takes consecutive primes `p < p'` (from `primesIn`, trial division `isPrimeTD`) and runs
  `checkN n p` for `p < n ≤ p'`. `chunk p top` does this from the prime `p` up to `top`. Four
  chunks with prime ends `2, 2503, 5003, 7507, 10007` cover `2 < n ≤ 10007`; each is checked by
  `decide +kernel` (each number up to `10007` is trial-divided once, and each `n` costs about
  `n - p` steps of `a` plus the moves of `b`).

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

/-- For fixed `n` and a prime `p`, walk `a = n - 2, n - 3, …, p` with `Q = n ! / a !`, carrying
`b` and `fb = b !` with every `c < b` having `c ! < Q`. Since `Q` only grows as `a` drops, `b`
only moves up: it advances while `b ! < Q`, and then `b ! ≠ Q` is checked unless
`(n, a, b) = (10, 7, 6)`. -/
def scanB (n p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, a, Q, b, fb =>
    if fb < Q then scanB n p f a Q (b + 1) (fb * (b + 1))
    else (fb != Q || (n == 10 && a == 7 && b == 6)) &&
      (decide (a ≤ p) || scanB n p f (a - 1) (Q * a) b fb)

theorem scanB_sound (n p : ℕ) : ∀ (f a Q b : ℕ), scanB n p f a Q b (b !) = true →
    a ! * Q = n ! → 0 < b → (∀ c, c < b → c ! < Q) →
    ∀ a', p ≤ a' → a' ≤ a → ∀ c, a' ! * c ! = n ! → n = 10 ∧ a' = 7 ∧ c = 6
  | 0, a, Q, b, h => by simp [scanB] at h
  | f + 1, a, Q, b, h => by
    intro hQ hb0 hinv a' hpa' ha' c hsol
    simp only [scanB] at h
    split_ifs at h with hlt
    · have hf : b ! * (b + 1) = (b + 1) ! := by rw [Nat.factorial_succ, Nat.mul_comm]
      rw [hf] at h
      refine scanB_sound n p f a Q (b + 1) h hQ (by omega) ?_ a' hpa' ha' c hsol
      intro c' hc'
      rcases Nat.lt_or_ge c' b with h1 | h1
      · exact hinv c' h1
      · rw [show c' = b by omega]; exact hlt
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases Nat.eq_or_lt_of_le ha' with rfl | hlt'
      · have hcQ : c ! = Q := by
          have hpos : 0 < a' ! := Nat.factorial_pos a'
          exact Nat.eq_of_mul_eq_mul_left hpos (hsol.trans hQ.symm)
        rcases Nat.lt_or_ge c b with hcb | hcb
        · have := hinv c hcb; omega
        rcases Nat.eq_or_lt_of_le hcb with rfl | hcb'
        · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at h1
          rcases h1 with h1 | ⟨⟨h1, h2⟩, h3⟩
          · exact absurd hcQ h1
          · exact ⟨h1, h2, h3⟩
        · have := (Nat.factorial_lt hb0).2 hcb'; omega
      · rcases h2 with h2 | h2
        · omega
        have hQ' : (a - 1) ! * (Q * a) = n ! := by
          obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
          rw [Nat.add_sub_cancel, ← hQ, Nat.factorial_succ]
          ring
        refine scanB_sound n p f (a - 1) (Q * a) b h2 hQ' hb0 ?_ a' hpa' (by omega) c hsol
        intro c' hc'
        have := hinv c' hc'
        have : Q ≤ Q * a := Nat.le_mul_of_pos_right Q (by omega)
        omega

/-- The check for `n` with the prime `p < n`: every `a` with `p ≤ a ≤ n - 2`. -/
def checkN (n p : ℕ) : Bool :=
  if n < p + 2 then true else scanB n p (2 * n) (n - 2) (n * (n - 1)) 1 1

theorem checkN_sound {n p : ℕ} (h : checkN n p = true) (hp : p.Prime) (hpn : p < n) {a b : ℕ}
    (ha : 2 ≤ a) (han : a + 2 ≤ n) (hba : b ≤ a) (hsol : a ! * b ! = n !) :
    n = 10 ∧ a = 7 ∧ b = 6 := by
  rcases Nat.lt_or_ge a p with hap | hap
  · exact (no_sol_of_prime hp hap hpn.le hba hsol).elim
  have hn : ¬ n < p + 2 := by omega
  simp only [checkN, hn, if_false] at h
  have hQ : (n - 2) ! * (n * (n - 1)) = n ! := by
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    ring
  have h1 : (1 : ℕ) ! = 1 := rfl
  refine scanB_sound n p (2 * n) (n - 2) (n * (n - 1)) 1 (h1 ▸ h) hQ Nat.one_pos ?_ a hap
    (by omega) b hsol
  intro c hc
  obtain rfl : c = 0 := by omega
  have : 4 ≤ n := by omega
  have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul this (by omega)
  simp only [Nat.factorial_zero]
  omega

/-- Walk consecutive entries `p, p'` of a list (of primes): every `n` with `p < n ≤ p'` passes
`checkN n p`. The last entry must be at least `top`. -/
def walk (top : ℕ) : List ℕ → Bool
  | p :: p' :: rest =>
    (List.range' (p + 1) (p' - p)).all (fun n => checkN n p) && walk top (p' :: rest)
  | [p] => decide (top ≤ p)
  | [] => false

theorem walk_sound (top : ℕ) : ∀ (L : List ℕ) (p : ℕ), walk top (p :: L) = true →
    (∀ x ∈ p :: L, x.Prime) → ∀ n, p < n → n ≤ top → ∀ a b, 2 ≤ a → a + 2 ≤ n →
      b ≤ a → a ! * b ! = n ! → n = 10 ∧ a = 7 ∧ b = 6
  | [], p, h => by
    intro _ n hpn hn
    simp only [walk, decide_eq_true_eq] at h
    omega
  | p' :: rest, p, h => by
    intro hpr n hpn hn a b ha han hba hsol
    simp only [walk, Bool.and_eq_true, List.all_eq_true] at h
    rcases Nat.lt_or_ge p' n with hp'n | hnp'
    · exact walk_sound top rest p' h.2 (fun x hx => hpr x (List.mem_cons_of_mem p hx)) n hp'n hn
        a b ha han hba hsol
    · have hmem : n ∈ List.range' (p + 1) (p' - p) := List.mem_range'_1.2 ⟨by omega, by omega⟩
      exact checkN_sound (h.1 n hmem) (hpr p List.mem_cons_self) hpn ha han hba hsol

/-- The primes in `[lo, lo + len)`, by trial division. -/
def primesIn (lo len : ℕ) : List ℕ := (List.range' lo len).filter isPrimeTD

/-- `p` is prime and the walk over `p` and the primes in `(p, top]` covers `p < n ≤ top`. -/
def chunk (p top : ℕ) : Bool := isPrimeTD p && walk top (p :: primesIn (p + 1) (top - p))

theorem chunk_sound {p top : ℕ} (h : chunk p top = true) {n a b : ℕ} (hpn : p < n)
    (hn : n ≤ top) (ha : 2 ≤ a) (han : a + 2 ≤ n) (hba : b ≤ a)
    (hsol : a ! * b ! = n !) : n = 10 ∧ a = 7 ∧ b = 6 := by
  rw [chunk, Bool.and_eq_true] at h
  refine walk_sound top _ p h.2 ?_ n hpn hn a b ha han hba hsol
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact prime_of_isPrimeTD h.1
  · exact prime_of_isPrimeTD (List.mem_filter.1 hx).2

theorem chunk_0 : chunk 2 2503 = true := by decide +kernel
theorem chunk_1 : chunk 2503 5003 = true := by decide +kernel
theorem chunk_2 : chunk 5003 7507 = true := by decide +kernel
theorem chunk_3 : chunk 7507 10007 = true := by decide +kernel

theorem sol_le_10000 {n a b : ℕ} (hn : n ≤ 10000) (ha : 2 ≤ a) (han : a + 2 ≤ n)
    (hba : b ≤ a) (hsol : a ! * b ! = n !) : n = 10 ∧ a = 7 ∧ b = 6 := by
  rcases Nat.lt_or_ge 2503 n with h1 | h1
  · rcases Nat.lt_or_ge 5003 n with h2 | h2
    · rcases Nat.lt_or_ge 7507 n with h3 | h3
      · exact chunk_sound chunk_3 h3 (by omega) ha han hba hsol
      · exact chunk_sound chunk_2 h2 h3 ha han hba hsol
    · exact chunk_sound chunk_1 h1 h2 ha han hba hsol
  · exact chunk_sound chunk_0 (by omega) h1 ha han hba hsol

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
    exact sol_le_10000 hle (by omega) (add_two_le h hb hna) hba h.symm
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
