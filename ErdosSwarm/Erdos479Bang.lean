import Mathlib
import FormalConjectures.ErdosProblems.«479»

/-!
# Erdős #479: Bang's theorem for base 2 and `n ∣ 2^n + 2^i` infinitely often

* `exists_prime_orderOf_two_eq` (**Bang's theorem**, Zsigmondy for `2^m - 1`): for every
  `m ≥ 2` with `m ≠ 6` there is a prime `p` such that `2` has multiplicative order exactly
  `m` modulo `p`.
* `neg_two_pow`: for every `i ≥ 1` the set of `n` with `2^n ≡ -2^i (mod n)` is infinite.
  This is FC's `Erdos479.erdos_479.variants.neg_two_pow`.

Proof of Bang's theorem, with `N = Φ_m(2) > 1`. For a prime `q ∣ N`, `2` is a root of `Φ_m`
modulo `q`, so `orderOf 2 = m / q^{v_q(m)}` (`isRoot_cyclotomic_prime_pow_mul_iff_of_charP`).
If no prime has order `m`, every prime factor of `N` divides `m`. Two such primes `a ≠ b`
give `b ∣ orderOf_a 2 ∣ a - 1`, so `b < a`, and symmetrically `a < b`: `N` is a power of
one prime `q ∣ m`. Lifting the exponent (`padicValNat.pow_sub_pow`) together with
`(X^{m/q} - 1) Φ_m ∣ X^m - 1` shows `q² ∤ N`, so `N = q`. Finally `q < Φ_m(2)` unless
`m = 6`, from Mathlib's bounds `(x - 1)^φ(n) < |Φ_n(x)|` and `Φ_n(2) < 3^φ(n)` applied to
`Φ_m(2) = Φ_{m/q}(2^q)` (if `q² ∣ m`) or `Φ_m(2) Φ_r(2) = Φ_r(2^q)` (if `m = q r`, `q ∤ r`).

The recursion: if `n ∣ 2^n + 2^i` and `2^i ≤ n`, write `n = K + i` (`K ≠ 3` by a direct
check). A prime `p` with `orderOf 2 = 2K` has `2^K ≡ -1 (mod p)` and `2K ∣ p - 1`, so
`p > n` and `n p ∣ 2^{n p} + 2^i`. Starting from `n = 2^i` this gives infinitely many `n`.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos479

open Polynomial

/-- If a prime `q` divides `Φ_m(2)`, then `2` has order `m / q^{v_q(m)}` modulo `q`. -/
theorem orderOf_two_mul_pow_eq {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hdvd : (q : ℤ) ∣ (cyclotomic m ℤ).eval 2) :
    orderOf (2 : ZMod q) * q ^ m.factorization q = m := by
  have := Fact.mk hq
  set k := m.factorization q
  set m' := m / q ^ k with hm'
  have hsplit : q ^ k * m' = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hndvd : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq hm.ne'
  have : NeZero (m' : ZMod q) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod q) q]; exact hndvd⟩
  have hroot : (cyclotomic (q ^ k * m') (ZMod q)).IsRoot 2 := by
    rw [hsplit, IsRoot.def, ← map_cyclotomic_int]
    have h2 : (2 : ZMod q) = ((2 : ℤ) : ZMod q) := by norm_num
    rw [h2, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdvd
  have hprim := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := k)).1 hroot
  rw [← hprim.eq_orderOf, mul_comm, hsplit]

/-- If a prime `q` divides both `m` and `Φ_m(2)`, then `q²` does not divide `Φ_m(2)`. -/
theorem sq_not_dvd_cyclotomic_eval {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hqm : q ∣ m)
    (hdvd : (q : ℤ) ∣ (cyclotomic m ℤ).eval 2) : ¬ (q : ℤ) ^ 2 ∣ (cyclotomic m ℤ).eval 2 := by
  intro hsq
  have hfact := Fact.mk hq
  have hA := orderOf_two_mul_pow_eq hm hq hdvd
  set k := m.factorization q with hk
  set r := orderOf (2 : ZMod q) with hr
  have hk1 : 1 ≤ k := (hq.dvd_iff_one_le_factorization hm.ne').1 hqm
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, zero_mul] at hA; omega
    · exact h
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h0 : (2 : ZMod 2) = 0 := rfl
    have h00 : orderOf (0 : ZMod 2) = 0 :=
      orderOf_eq_zero_iff'.2 (fun n hn => by rw [zero_pow hn.ne']; exact zero_ne_one)
    rw [hr, h0, h00] at hr0
    exact lt_irrefl 0 hr0
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hpow : (2 : ZMod q) ^ r = 1 := pow_orderOf_eq_one 2
  have hqdvd : q ∣ 2 ^ r - 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod q) q, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [hpow, sub_self]
  have hq2pow : ¬ q ∣ 2 ^ r := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  have hlt : 1 < 2 ^ r := Nat.one_lt_two_pow hr0.ne'
  have lte : ∀ j, padicValNat q ((2 ^ r) ^ (q ^ j) - 1) = padicValNat q (2 ^ r - 1) + j := by
    intro j
    have := padicValNat.pow_sub_pow (p := q) hodd hlt hqdvd hq2pow
      (n := q ^ j) (pow_ne_zero _ hq.ne_zero)
    simpa [padicValNat.prime_pow] using this
  set v := padicValNat q (2 ^ r - 1)
  have hd : m / q ∈ m.properDivisors :=
    Nat.mem_properDivisors.2 ⟨Nat.div_dvd_of_dvd hqm, Nat.div_lt_self hm hq.one_lt⟩
  have hev := Polynomial.eval_dvd (x := (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hd)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hev
  have h3 : (q : ℤ) ^ 2 * (2 ^ (m / q) - 1) ∣ 2 ^ m - 1 := by
    rw [mul_comm]; exact (mul_dvd_mul_left _ hsq).trans hev
  have h3n : q ^ 2 * (2 ^ (m / q) - 1) ∣ 2 ^ m - 1 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    exact h3
  have hm_eq : m = r * q ^ k := hA.symm
  have hd_eq : m / q = r * q ^ (k - 1) := by
    have : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ]; congr 1; omega
    rw [hm_eq, this, ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
  have hvm : padicValNat q (2 ^ m - 1) = v + k := by rw [hm_eq, pow_mul, lte]
  have hvd : padicValNat q (2 ^ (m / q) - 1) = v + (k - 1) := by rw [hd_eq, pow_mul, lte]
  have hne : 2 ^ m - 1 ≠ 0 := by have := Nat.one_lt_two_pow hm.ne'; omega
  have key : q ^ (v + k + 1) ∣ 2 ^ m - 1 := by
    have : q ^ (v + k + 1) = q ^ 2 * q ^ (v + (k - 1)) := by rw [← pow_add]; congr 1; omega
    rw [this]
    exact (mul_dvd_mul_left _ (hvd ▸ pow_padicValNat_dvd)).trans h3n
  have := (padicValNat_dvd_iff_le hne).1 key
  omega

/-- `q + 2 ≤ 2^q` for `q ≥ 2`. -/
theorem add_two_le_two_pow {q : ℕ} (hq : 2 ≤ q) : q + 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- `3q + 1 ≤ 2^q` for `q ≥ 5`. -/
theorem three_mul_add_one_le_two_pow {q : ℕ} (hq : 5 ≤ q) : 3 * q + 1 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- Basic facts about a prime `q ∣ Φ_m(2)`: it is odd, and `2` has order at least `2`
dividing `q - 1` modulo `q`. -/
theorem prime_dvd_cyclotomic_facts {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hdvd : (q : ℤ) ∣ (cyclotomic m ℤ).eval 2) :
    q ≠ 2 ∧ 2 ≤ orderOf (2 : ZMod q) ∧ orderOf (2 : ZMod q) ∣ q - 1 := by
  have hfact := Fact.mk hq
  have hA := orderOf_two_mul_pow_eq hm hq hdvd
  have hr0 : 0 < orderOf (2 : ZMod q) := by
    rcases Nat.eq_zero_or_pos (orderOf (2 : ZMod q)) with h | h
    · rw [h, zero_mul] at hA; omega
    · exact h
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h0 : (2 : ZMod 2) = 0 := rfl
    have h00 : orderOf (0 : ZMod 2) = 0 :=
      orderOf_eq_zero_iff'.2 (fun n hn => by rw [zero_pow hn.ne']; exact zero_ne_one)
    rw [h0, h00] at hr0
    exact lt_irrefl 0 hr0
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  refine ⟨hq2, ?_, ZMod.orderOf_dvd_card_sub_one h20⟩
  by_contra hlt
  have h1 : orderOf (2 : ZMod q) = 1 := by omega
  rw [orderOf_eq_one_iff] at h1
  have : ((1 : ℕ) : ZMod q) = 0 := by
    have h' : (2 : ZMod q) - 1 = 0 := by rw [h1, sub_self]
    have : (2 : ZMod q) - 1 = 1 := by norm_num
    rw [this] at h'; exact_mod_cast h'
  rw [CharP.cast_eq_zero_iff (ZMod q) q] at this
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

/-- The key size estimate: a prime `q` dividing both `m` and `Φ_m(2)` is smaller than
`Φ_m(2)`, except when `m = 6`. -/
theorem lt_cyclotomic_eval {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hqm : q ∣ m)
    (hdvd : (q : ℤ) ∣ (cyclotomic m ℤ).eval 2) (h6 : m ≠ 6) :
    (q : ℤ) < (cyclotomic m ℤ).eval 2 := by
  have hfact := Fact.mk hq
  obtain ⟨hq2, hr2, hrq⟩ := prime_dvd_cyclotomic_facts hm hq hdvd
  have hA := orderOf_two_mul_pow_eq hm hq hdvd
  set k := m.factorization q with hk
  set r := orderOf (2 : ZMod q) with hr
  have hk1 : 1 ≤ k := (hq.dvd_iff_one_le_factorization hm.ne').1 hqm
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rcases Nat.lt_or_ge 1 k with hk2 | hk1'
  · have hqq : q * q ∣ m := by
      rw [← pow_two]; exact (Nat.pow_dvd_pow q hk2).trans (Nat.ordProj_dvd m q)
    have hdiv : q ∣ m / q := Nat.dvd_div_of_mul_dvd hqq
    have hexp := cyclotomic_expand_eq_cyclotomic hq hdiv ℤ
    rw [Nat.div_mul_cancel hqm] at hexp
    rw [← hexp, expand_eval]
    have hmq : q ≤ m / q :=
      Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos) hdiv
    have h2 : 1 < m / q := by omega
    have h2q : 2 ^ q ≠ 1 := by have := add_two_le_two_pow hq.two_le; omega
    have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval h2 h2q
    have hpos := cyclotomic_pos' (m / q) (R := ℤ) (x := (2 : ℤ) ^ q)
      (one_lt_pow₀ (by norm_num) hq.ne_zero)
    have hle : 2 ^ q - 1 ≤ (2 ^ q - 1) ^ (m / q).totient :=
      Nat.le_self_pow (Nat.totient_pos.2 (by omega)).ne' _
    have hql : q < 2 ^ q - 1 := by have := add_two_le_two_pow hq.two_le; omega
    push_cast at hb
    rw [← Int.natAbs_of_nonneg hpos.le]
    exact_mod_cast (hql.trans_le hle).trans hb
  · have hk' : k = 1 := by omega
    rw [hk', pow_one] at hA
    have hq1 : 0 < q - 1 := by omega
    have hrle : r ≤ q - 1 := Nat.le_of_dvd hq1 hrq
    have hndvd : ¬ q ∣ r := fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
    rcases (by omega : r = 2 ∨ 3 ≤ r) with hr2' | hr3
    · have h := pow_orderOf_eq_one (2 : ZMod q)
      rw [← hr, hr2'] at h
      have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h
      rw [CharP.cast_eq_zero_iff (ZMod q) q] at h3
      have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h3
      exact absurd (by rw [← hA, hr2', this]) h6
    · have hq5 : 5 ≤ q := by
        rcases (by omega : q = 4 ∨ 5 ≤ q) with h | h
        · exact absurd (h ▸ hq) (by decide)
        · exact h
      have hexp := cyclotomic_expand_eq_cyclotomic_mul hq hndvd ℤ
      have hev := congrArg (eval (2 : ℤ)) hexp
      rw [expand_eval, eval_mul, hA] at hev
      have hr1 : 1 < r := by omega
      have h2q : 2 ^ q ≠ 1 := by have := add_two_le_two_pow hq.two_le; omega
      have hlow := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hr1 h2q
      have hposC := cyclotomic_pos' r (R := ℤ) (x := (2 : ℤ) ^ q)
        (one_lt_pow₀ (by norm_num) hq.ne_zero)
      have hposB := cyclotomic_pos' r (R := ℤ) (x := (2 : ℤ)) (by norm_num)
      have hup : (((cyclotomic r ℤ).eval 2 : ℤ) : ℝ) < 3 ^ r.totient := by
        have := cyclotomic_eval_lt_add_one_pow_totient (n := r) (q := (2 : ℝ)) hr3 (by norm_num)
        rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, ← map_cyclotomic_int,
          eval_intCast_map, eq_intCast] at this
        norm_num at this
        exact_mod_cast this
      have hupZ : (cyclotomic r ℤ).eval 2 < 3 ^ r.totient := by exact_mod_cast hup
      push_cast at hlow
      have hlowZ : ((2 : ℤ) ^ q - 1) ^ r.totient < (cyclotomic r ℤ).eval ((2 : ℤ) ^ q) := by
        have h := (Nat.cast_lt (α := ℤ)).2 hlow
        rw [Int.natCast_natAbs, abs_of_pos hposC] at h
        push_cast [Nat.cast_sub Nat.one_le_two_pow] at h
        exact h
      by_contra hle
      push Not at hle
      have h3q : (3 * q : ℤ) ≤ 2 ^ q - 1 := by
        have := three_mul_add_one_le_two_pow hq5
        have : (3 * q + 1 : ℤ) ≤ 2 ^ q := by exact_mod_cast this
        linarith
      have ht : 0 < r.totient := Nat.totient_pos.2 (by omega)
      have hqpow : (q : ℤ) ≤ (q : ℤ) ^ r.totient := by
        exact_mod_cast Nat.le_self_pow ht.ne' q
      have hlow' : (3 : ℤ) ^ r.totient * q < (cyclotomic r ℤ).eval ((2 : ℤ) ^ q) := by
        calc (3 : ℤ) ^ r.totient * q ≤ (3 : ℤ) ^ r.totient * (q : ℤ) ^ r.totient := by
              gcongr
          _ = (3 * q : ℤ) ^ r.totient := by ring
          _ ≤ ((2 : ℤ) ^ q - 1) ^ r.totient := by
              gcongr
          _ < _ := hlowZ
      rw [hev] at hlow'
      have : (cyclotomic m ℤ).eval 2 * (cyclotomic r ℤ).eval 2 ≤
          (q : ℤ) * (cyclotomic r ℤ).eval 2 := by gcongr
      nlinarith

/-- **Bang's theorem** (Zsigmondy's theorem for `2^m - 1`): for every `m ≥ 2` with `m ≠ 6`
there is a prime `p` modulo which `2` has order exactly `m`. -/
theorem exists_prime_orderOf_two_eq (m : ℕ) (hm : 2 ≤ m) (h6 : m ≠ 6) :
    ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = m := by
  have hm0 : 0 < m := by omega
  have hpos : 0 < (cyclotomic m ℤ).eval 2 := cyclotomic_pos' m (by norm_num)
  have h1 : 1 < ((cyclotomic m ℤ).eval 2).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := m) (q := 2) (by omega) (by norm_num)
    simpa using this
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ((cyclotomic m ℤ).eval 2).natAbs := ⟨_, rfl⟩
  rw [← hN] at h1
  have hNΦ : (N : ℤ) = (cyclotomic m ℤ).eval 2 := by rw [hN]; exact Int.natAbs_of_nonneg hpos.le
  by_contra hno
  push Not at hno
  have hdvdZ : ∀ q, q ∣ N → (q : ℤ) ∣ (cyclotomic m ℤ).eval 2 := fun q h => by
    rw [← hNΦ]; exact_mod_cast h
  have hall : ∀ q, q.Prime → q ∣ N → q ∣ m := by
    intro q hq hqN
    by_contra hqm
    have hA := orderOf_two_mul_pow_eq hm0 hq (hdvdZ q hqN)
    rw [Nat.factorization_eq_zero_of_not_dvd hqm, pow_zero, mul_one] at hA
    exact hno q hq hA
  have key : ∀ a b, a.Prime → b.Prime → a ∣ N → b ∣ N → a ≠ b → b < a := by
    intro a b ha hb haN hbN hab
    have hAa := orderOf_two_mul_pow_eq hm0 ha (hdvdZ a haN)
    obtain ⟨-, hr2, hrq⟩ := prime_dvd_cyclotomic_facts hm0 ha (hdvdZ a haN)
    have hbm := hall b hb hbN
    rw [← hAa] at hbm
    have hcop : Nat.Coprime b (a ^ m.factorization a) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hb ha).2 (Ne.symm hab))
    have hbr : b ∣ orderOf (2 : ZMod a) := hcop.dvd_of_dvd_mul_right hbm
    have := Nat.le_of_dvd (by omega) hbr
    have := Nat.le_of_dvd (by have := ha.two_le; omega) hrq
    omega
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hqN : N.minFac ∣ N := Nat.minFac_dvd N
  have huniq : ∀ {d}, d.Prime → d ∣ N → d = N.minFac := by
    intro d hd hdN
    by_contra hne
    have := key d _ hd hq hdN hqN hne
    have := key _ d hq hd hqN hdN (Ne.symm hne)
    omega
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : N ≠ 0) huniq
  have hqm := hall _ hq hqN
  have hB := sq_not_dvd_cyclotomic_eval hm0 hq hqm (hdvdZ _ hqN)
  have hC := lt_cyclotomic_eval hm0 hq hqm (hdvdZ _ hqN) h6
  generalize N.minFac = q at hpow hq hB hC
  generalize N.primeFactorsList.length = e at hpow
  have he : e ≤ 1 := by
    by_contra hcon
    apply hB
    rw [← hNΦ]
    have : q ^ 2 ∣ N := by
      rw [hpow]; exact Nat.pow_dvd_pow _ (by omega)
    exact_mod_cast this
  have hle : N ≤ q := by
    rw [hpow]
    calc q ^ e ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos he
      _ = q := pow_one _
  rw [← hNΦ] at hC
  have : (N : ℤ) ≤ q := by exact_mod_cast hle
  omega

/-- `2i ≤ 2^i` for `i ≥ 1`. -/
theorem two_mul_le_two_pow {i : ℕ} (hi : 1 ≤ i) : 2 * i ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]; omega

/-- One step of the recursion: from `n ∣ 2^n + 2^i` with `2^i ≤ n`, Bang's prime `p` of order
`2(n - i)` gives the larger solution `n * p`. -/
theorem exists_larger_of_bang
    (bang : ∀ m : ℕ, 2 ≤ m → m ≠ 6 → ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = m)
    {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ^ i ≤ n)
    (hdvd : n ∣ 2 ^ n + 2 ^ i) : ∃ N, n < N ∧ 2 ^ i ≤ N ∧ N ∣ 2 ^ N + 2 ^ i := by
  have hin : i < n := lt_of_lt_of_le Nat.lt_two_pow_self hn
  obtain ⟨K, hK⟩ : ∃ K, n = K + i := ⟨n - i, by omega⟩
  have hK0 : 0 < K := by omega
  have h2i := two_mul_le_two_pow hi
  have hK3 : K ≠ 3 := by
    intro h3
    subst h3
    have hi3 : i ≤ 3 := by omega
    interval_cases i <;> subst hK <;> revert hdvd hn <;> decide
  obtain ⟨p, hp, hord⟩ := bang (2 * K) (by omega) (by omega)
  have hfp := Fact.mk hp
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := pow_orderOf_eq_one (2 : ZMod p)
    rw [hord, h, zero_pow (by omega)] at this
    exact zero_ne_one this
  have hdvdp1 : 2 * K ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h20
  have hpK : (2 : ZMod p) ^ K = -1 := by
    have hsq : (2 : ZMod p) ^ K * 2 ^ K = 1 := by
      rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · exact absurd h (pow_ne_one_of_lt_orderOf (by omega) (by omega))
    · exact h
  have hp2 := hp.two_le
  have hp_gt : n < p := by
    have := Nat.le_of_dvd (by omega) hdvdp1
    omega
  have hcop : Nat.Coprime n p :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  have hnp : n < n * p := by nlinarith
  refine ⟨n * p, hnp, hn.trans hnp.le, ?_⟩
  apply hcop.mul_dvd_of_dvd_of_dvd
  · obtain ⟨t, ht⟩ := hdvdp1
    have hp_eq : p = 2 * K * t + 1 := by omega
    have hexp : n * p - i = K * (2 * (n * t) + 1) := by
      apply Nat.sub_eq_of_eq_add
      rw [hp_eq, hK]; ring
    have hle : i ≤ n * p := by omega
    have h2 : 2 ^ (n * p) + 2 ^ i = 2 ^ i * (2 ^ (n * p - i) + 1) := by
      rw [mul_add, ← pow_add, Nat.add_sub_cancel' hle, mul_one]
    have h3 : 2 ^ n + 2 ^ i = 2 ^ i * (2 ^ K + 1) := by
      rw [hK, mul_add, ← pow_add, add_comm i K, mul_one]
    rw [h2]
    refine hdvd.trans ?_
    rw [h3]
    apply mul_dvd_mul_left
    rw [hexp, pow_mul]
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ K) 1 (odd_two_mul_add_one (n * t))
    simpa using this
  · rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [mul_comm n p, pow_mul, ZMod.pow_card, hK, pow_add, hpK]
    ring

/-- From Bang's theorem: for every `i ≥ 1` there are infinitely many `n` with
`n ∣ 2^n + 2^i`. -/
theorem neg_two_pow_of_bang
    (bang : ∀ m : ℕ, 2 ≤ m → m ≠ 6 → ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = m) :
    ∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] }.Infinite := by
  intro i hi
  have hmem : ∀ n : ℕ, n ∣ 2 ^ n + 2 ^ i →
      n ∈ { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] } := by
    intro n h
    show (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)]
    rw [Int.modEq_iff_dvd]
    have h' : (n : ℤ) ∣ 2 ^ n + 2 ^ i := by exact_mod_cast h
    have he : -(2 : ℤ) ^ i - 2 ^ n = -(2 ^ n + 2 ^ i) := by ring
    rw [he]
    exact dvd_neg.2 h'
  have hgt : ∀ B, ∃ n, B < n ∧ 2 ^ i ≤ n ∧ n ∣ 2 ^ n + 2 ^ i := by
    intro B
    induction B with
    | zero =>
      exact ⟨2 ^ i, by positivity, le_rfl,
        dvd_add (Nat.pow_dvd_pow 2 Nat.lt_two_pow_self.le) dvd_rfl⟩
    | succ B ih =>
      obtain ⟨n, hBn, hn, hd⟩ := ih
      obtain ⟨N, hnN, hN, hdN⟩ := exists_larger_of_bang bang hi hn hd
      exact ⟨N, by omega, hN, hdN⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hBn, -, hd⟩ := hgt B
  exact ⟨n, hmem n hd, hBn⟩

/-- **Erdős #479, `variants.neg_two_pow`.** For every `i ≥ 1` there are infinitely many `n`
with `2^n ≡ -2^i (mod n)`. -/
theorem neg_two_pow :
    ∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] }.Infinite :=
  neg_two_pow_of_bang exists_prime_orderOf_two_eq

end ErdosSwarm.Erdos479
