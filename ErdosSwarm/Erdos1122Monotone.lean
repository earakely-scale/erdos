import FormalConjectures.ErdosProblems.«1122»

/-!
# Erdős #1122: monotone additive functions are `c log n` (Erdős 1946)

Let `f : ℕ → ℝ` be additive (`f(ab) = f(a) + f(b)` for coprime `a, b > 0`) with
`f(n) ≤ f(n + 1)` for `n ≥ 1`. Then `f(1) = 0`, so `f ≥ 0` on `n ≥ 1`.

1. Growth. `2^(K+1) + 1` is odd, so `f(2^(K+2) + 1) ≤ f(2(2^(K+1) + 1)) = f(2) + f(2^(K+1) + 1)`, and
   `f(n) ≤ K f(2) + f(3)` for `n ≤ 2^(K+1) + 1`.
2. Prime powers. For a prime `p`, `k ≥ 0` and `m = pt + 1` (coprime to `p`),
   `p^k (pm - 1) ≤ p^(k+1) m ≤ p^k (pm + 1)`, and all three products split. So both
   `D_k = f(p^(k+1)) - f(p^k)` and `D_0 = f(p)` lie in `[f(pm - 1) - f(m), f(pm + 1) - f(m)]`, and
   `|D_k - f(p)| ≤ f(pm + 1) - f(pm - 1)`. These intervals are disjoint for `t = 0, 1, …`, so
   telescoping gives `T |D_k - f(p)| ≤ f(p²T + p - 1)`, which is `O(log T)` by step 1.
   Hence `D_k = f(p)` and `f(p^k) = k f(p)`.
3. Primes. For primes `p, q` and `k = 2^i`, let `j = ⌊log_p q^k⌋`. Then
   `k f(q) = f(q^k) ≤ f(p^(j+1)) = (j + 1) f(p)` and `j log p ≤ k log q`, so
   `k (f(q) log p - f(p) log q) ≤ f(p) log p` for all `k`; hence `f(q)/log q = f(p)/log p`.
4. With `c = f(2)/log 2`, induction on prime powers and coprime products gives `f(n) = c log n`.
-/
namespace ErdosSwarm.Erdos1122

/-- If `2^i * x ≤ M` for every `i`, then `x ≤ 0`. -/
lemma nonpos_of_pow_two_mul_le {x M : ℝ} (h : ∀ i : ℕ, (2 : ℝ) ^ i * x ≤ M) : x ≤ 0 := by
  by_contra hx
  have hx : 0 < x := not_le.1 hx
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (M / x) (by norm_num : (1 : ℝ) < 2)
  have := h i
  rw [div_lt_iff₀ hx] at hi
  linarith

/-- If `2^j * x ≤ A j + B` for every `j`, then `x ≤ 0`. -/
lemma nonpos_of_pow_two_mul_le_linear {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ j : ℕ, (2 : ℝ) ^ j * x ≤ A * j + B) : x ≤ 0 := by
  refine nonpos_of_pow_two_mul_le (M := 2 * A + B) fun i => ?_
  have h2 := h (2 * i)
  have hi : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have e : (2 : ℝ) ^ (2 * i) = 2 ^ i * 2 ^ i := by rw [two_mul, pow_add]
  rw [e] at h2
  push_cast at h2
  have h3 : A * (2 * i) + B ≤ 2 ^ i * (2 * A + B) := by nlinarith
  have h4 : 2 ^ i * (2 ^ i * x) ≤ 2 ^ i * (2 * A + B) := by nlinarith
  exact le_of_mul_le_mul_left h4 hpos

section

variable {f : ℕ → ℝ}
  (hf : ∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b)
  (hmono : ∀ n ≥ 1, f n ≤ f (n + 1))

include hmono in
lemma mono_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : f m ≤ f n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact ih.trans (hmono n (hm.trans hmn))

include hf in
lemma f_one : f 1 = 0 := by
  have := hf 1 one_pos 1 one_pos (Nat.coprime_one_left 1)
  simp only [mul_one] at this
  linarith

include hf hmono in
lemma nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ f n := by
  have := mono_of_le hmono le_rfl hn
  rwa [f_one hf] at this

include hf hmono in
/-- `f(2^(K+1) + 1) ≤ K f(2) + f(3)`. -/
lemma pow_two_add_one_le (K : ℕ) : f (2 ^ (K + 1) + 1) ≤ K * f 2 + f 3 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hodd : Nat.Coprime 2 (2 ^ (K + 1) + 1) := by
      rw [Nat.coprime_two_left]
      exact (Nat.even_pow.2 ⟨even_two, Nat.succ_ne_zero K⟩).add_one
    have hp : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    have h1 := hmono (2 ^ (K + 1 + 1) + 1) (by omega)
    have h2 := hf 2 two_pos (2 ^ (K + 1) + 1) (by omega) hodd
    have e : 2 ^ (K + 1 + 1) + 1 + 1 = 2 * (2 ^ (K + 1) + 1) := by ring
    rw [e, h2] at h1
    push_cast
    linarith

include hf hmono in
lemma le_of_le_pow {n : ℕ} (K : ℕ) (hn : 1 ≤ n) (h : n ≤ 2 ^ (K + 1) + 1) :
    f n ≤ K * f 2 + f 3 :=
  (mono_of_le hmono hn h).trans (pow_two_add_one_le hf hmono K)

include hf hmono in
/-- The sandwich: with `m = p t + 1`, `p^k (p m - 1) ≤ p^(k+1) m ≤ p^k (p m + 1)`. -/
lemma sandwich {p : ℕ} (hp : p.Prime) (k t : ℕ) :
    f (p ^ k) + f (p * (p * t) + (p - 1)) ≤ f (p ^ (k + 1)) + f (p * t + 1) ∧
      f (p ^ (k + 1)) + f (p * t + 1) ≤ f (p ^ k) + f (p * (p * t + 1) + 1) := by
  have h2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have cL : Nat.Coprime p (p * (p * t) + (p - 1)) := by
    rw [Nat.coprime_mul_left_add_right]
    have e : p = (p - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [add_comm]
    exact Nat.coprime_add_self_left.2 (Nat.coprime_one_left _)
  have cm : Nat.Coprime p (p * t + 1) := by
    rw [Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right _
  have cU : Nat.Coprime p (p * (p * t + 1) + 1) := by
    rw [Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right _
  have eL := hf (p ^ k) hpk _ (by omega) (Nat.Coprime.pow_left k cL)
  have em := hf (p ^ (k + 1)) (pow_pos hp.pos _) _ (by omega) (Nat.Coprime.pow_left (k + 1) cm)
  have eU := hf (p ^ k) hpk _ (by omega) (Nat.Coprime.pow_left k cU)
  have e1 : p ^ (k + 1) * (p * t + 1) = p ^ k * (p * (p * t) + p) := by ring
  have e2 : p * (p * t + 1) + 1 = p * (p * t) + p + 1 := by ring
  rw [e1] at em
  rw [e2] at eU ⊢
  have l1 : p ^ k * (p * (p * t) + (p - 1)) ≤ p ^ k * (p * (p * t) + p) :=
    Nat.mul_le_mul_left _ (by omega)
  have l2 : p ^ k * (p * (p * t) + p) ≤ p ^ k * (p * (p * t) + p + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have m1 := mono_of_le hmono (Nat.mul_pos hpk (by omega)) l1
  have m2 := mono_of_le hmono (Nat.mul_pos hpk (by omega)) l2
  constructor <;> linarith

include hf hmono in
/-- `f(p^(k+1)) = f(p^k) + f(p)`. -/
lemma pow_succ_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    f (p ^ (k + 1)) = f (p ^ k) + f p := by
  set D := f (p ^ (k + 1)) - f (p ^ k) - f p with hD
  have h2 := hp.two_le
  have f1 := f_one hf
  -- `|D| ≤ f(U t) - f(L t)`
  have hbd : ∀ t : ℕ, |D| ≤ f (p * (p * t + 1) + 1) - f (p * (p * t) + (p - 1)) := by
    intro t
    obtain ⟨a1, a2⟩ := sandwich hf hmono hp k t
    obtain ⟨b1, b2⟩ := sandwich hf hmono hp 0 t
    simp only [pow_zero, zero_add, pow_one, f1] at b1 b2
    rw [abs_le]; constructor <;> linarith
  -- telescoping
  have hsum : ∀ T : ℕ, (T : ℝ) * |D| ≤ f (p * (p * T) + (p - 1)) - f (p * (p * 0) + (p - 1)) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hU : p * (p * T + 1) + 1 ≤ p * (p * (T + 1)) + (p - 1) := by
        have : p * (p * (T + 1)) = p * (p * T) + p * p := by ring
        have : 4 ≤ p * p := by nlinarith
        have : p * (p * T + 1) = p * (p * T) + p := by ring
        omega
      have m := mono_of_le hmono (by omega) hU
      have := hbd T
      push_cast
      linarith
  have hL0 : 0 ≤ f (p * (p * 0) + (p - 1)) := nonneg hf hmono (by simp; omega)
  have f2 : 0 ≤ f 2 := nonneg hf hmono (by norm_num)
  have f3 : 0 ≤ f 3 := nonneg hf hmono (by norm_num)
  have key : ∀ j : ℕ, (2 : ℝ) ^ j * |D| ≤ f 2 * j + (2 * p * f 2 + f 3) := by
    intro j
    have hs := hsum (2 ^ j)
    push_cast at hs
    have hp' : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
    have a : p * (p * 2 ^ j) ≤ 2 ^ p * (2 ^ p * 2 ^ j) :=
      Nat.mul_le_mul hp' (Nat.mul_le_mul_right _ hp')
    have b : 2 ^ p * (2 ^ p * 2 ^ j) = 2 ^ (2 * p + j) := by ring
    have c : 2 ^ p ≤ 2 ^ (2 * p + j) := Nat.pow_le_pow_right two_pos (by omega)
    have d : 2 ^ (2 * p + j + 1) = 2 * 2 ^ (2 * p + j) := by ring
    have hL : p * (p * 2 ^ j) + (p - 1) ≤ 2 ^ (2 * p + j + 1) + 1 := by omega
    have := le_of_le_pow hf hmono (2 * p + j) (by omega) hL
    push_cast at this
    nlinarith
  have hD0 := nonpos_of_pow_two_mul_le_linear f2 (by positivity) key
  have : D = 0 := abs_nonpos_iff.1 hD0
  linarith

include hf hmono in
/-- `f(p^k) = k f(p)` for primes `p`. -/
lemma prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : f (p ^ k) = k * f p := by
  induction k with
  | zero => simp [f_one hf]
  | succ k ih => rw [pow_succ_eq hf hmono hp, ih]; push_cast; ring

include hf hmono in
/-- `f(q) log p ≤ f(p) log q` for primes `p`, `q`. -/
lemma ratio_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    f q * Real.log p ≤ f p * Real.log q := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have fp : 0 ≤ f p := nonneg hf hmono hp.one_lt.le
  have := nonpos_of_pow_two_mul_le (x := f q * Real.log p - f p * Real.log q)
    (M := f p * Real.log p) fun i => ?_
  · linarith
  set k := 2 ^ i with hk
  set j := Nat.log p (q ^ k)
  have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
  have a1 : q ^ k < p ^ (j + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have a2 : p ^ j ≤ q ^ k := Nat.pow_log_le_self p hqk
  have m := mono_of_le hmono (Nat.one_le_iff_ne_zero.2 hqk) a1.le
  rw [prime_pow hf hmono hq, prime_pow hf hmono hp] at m
  have l : (j : ℝ) * Real.log p ≤ k * Real.log q := by
    rw [← Real.log_pow, ← Real.log_pow]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast a2)
  have hk' : ((k : ℕ) : ℝ) = (2 : ℝ) ^ i := by simp [hk]
  rw [hk'] at m l
  push_cast at m
  nlinarith

include hf hmono in
theorem monotone_eq_log :
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n := by
  refine ⟨f 2 / Real.log 2, fun n => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprime : ∀ p : ℕ, p.Prime → f p = f 2 / Real.log 2 * Real.log p := by
    intro p hp
    have h1 := ratio_le hf hmono hp Nat.prime_two
    have h2 := ratio_le hf hmono Nat.prime_two hp
    push_cast at h1 h2
    field_simp
    linarith
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; simp [f_one hf]
  | prime_pow p k hp _ =>
    intro _
    rw [prime_pow hf hmono hp, hprime p hp]
    push_cast
    rw [Real.log_pow]
    ring
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [hf a (by omega) b (by omega) hab, iha (by omega), ihb (by omega)]
    push_cast
    rw [Real.log_mul (by exact_mod_cast (show a ≠ 0 by omega))
      (by exact_mod_cast (show b ≠ 0 by omega))]
    ring

end

end ErdosSwarm.Erdos1122
