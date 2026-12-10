import Mathlib
import FormalConjectures.ErdosProblems.«649»

/-!
# Erdős #649: largest prime factors of `n` and `n + 1`

FC `Erdos649.erdos_649` asks whether for all distinct primes `p, q` some `n` has
`P(n) = p` and `P(n + 1) = q`, where `P` is `Nat.maxPrimeFac`. The answer is no, and
FC `Erdos649.erdos_649.variants.tong` (Alan Tong's argument) says more: for every prime `p`
infinitely many primes `q` have no such `n`.

Tong's argument. Let `M = 8 · p!` and let `q` be a prime with `q ≡ -1 (mod M)`; Dirichlet's
theorem (`Nat.infinite_setOfPred_prime_and_eq_mod`) gives infinitely many. Then `q ≡ 7 (mod 8)`
and `q ≡ -1 (mod r)` for every prime `r ≤ p`, and `q > p`. Every prime `r ≤ p` is a square
modulo `q`: for `r = 2` because `q ≡ 7 (mod 8)`; for `r ≡ 1 (mod 4)` by reciprocity, since
`-1` is a square modulo `r`; for `r ≡ 3 (mod 4)` by reciprocity (both are `3 mod 4`), since `-1`
is not a square modulo `r`. If `P(n) = p` then `n ≠ 0` and every prime factor of `n` is at most
`p`, so `n` is a square modulo `q`. If also `P(n + 1) = q`, then `q ∣ n + 1`, so `-1` is a square
modulo `q`, which is false because `q ≡ 3 (mod 4)`.

The main statement follows from the case `p = 2`, `q = 31` (`16 ∣ 32`).
-/

namespace ErdosSwarm.Erdos649

open Nat

/-- A natural number all of whose prime factors are squares modulo `q` is a square modulo `q`. -/
theorem isSquare_of_forall_prime_dvd (q : ℕ) (n : ℕ)
    (h : ∀ r, r.Prime → r ∣ n → IsSquare (r : ZMod q)) : IsSquare (n : ZMod q) := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime r hr => exact h r hr dvd_rfl
  | mul a b ha hb =>
    push_cast
    exact (ha fun r hr hra => h r hr (dvd_mul_of_dvd_left hra b)).mul
      (hb fun r hr hrb => h r hr (dvd_mul_of_dvd_right hrb a))

/-- If `d ∣ q + 1` then `q ≡ -1` modulo `d`. -/
theorem natCast_eq_neg_one_of_dvd {d q : ℕ} (h : d ∣ q + 1) : (q : ZMod d) = -1 := by
  have h0 : ((q + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- If `q` is a prime with `8 · p! ∣ q + 1`, every prime `r ≤ p` is a square modulo `q`. -/
theorem isSquare_prime_of_le {p q r : ℕ} (hq : q.Prime) (hM : 8 * p ! ∣ q + 1)
    (hr : r.Prime) (hrp : r ≤ p) : IsSquare (r : ZMod q) := by
  have := Fact.mk hq
  have := Fact.mk hr
  have h8 : 8 ∣ q + 1 := dvd_trans (dvd_mul_right 8 _) hM
  have hq8 : q % 8 = 7 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpq : p < q := by
    have hpos : 0 < q + 1 := by omega
    have h1 := Nat.le_of_dvd hpos hM
    have h2 := Nat.self_le_factorial p
    omega
  have hrq : r ≠ q := by omega
  have hqr : (q : ZMod r) = -1 :=
    natCast_eq_neg_one_of_dvd
      (dvd_trans (Nat.dvd_factorial hr.pos hrp) (dvd_trans (dvd_mul_left _ 8) hM))
  rcases hr.eq_two_or_odd with rfl | hodd
  · exact_mod_cast (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inr hq8)
  · have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases hr4 with hr1 | hr3
    · have hr2 : r ≠ 2 := by omega
      refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := r) (q := q) hr1 hq2).1 ?_
      rw [hqr]
      exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
    · refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := q) (q := r)
        (by omega) hr3 (Ne.symm hrq)).2 ?_
      rw [hqr]
      exact fun hsq => (ZMod.exists_sq_eq_neg_one_iff.1 hsq) hr3

/-- Tong's key step: if `p` and `q` are primes with `8 · p! ∣ q + 1`, no `n` has
`P(n) = p` and `P(n + 1) = q`. -/
theorem not_exists_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hM : 8 * p ! ∣ q + 1) :
    ¬ ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  rintro ⟨n, hn, hn1⟩
  have := Fact.mk hq
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.maxPrimeFac_zero] at hn
    exact hp.ne_zero hn.symm
  have hsq : IsSquare (n : ZMod q) := by
    refine isSquare_of_forall_prime_dvd q n fun r hr hrn => ?_
    exact isSquare_prime_of_le hq hM hr (hn ▸ Nat.le_maxPrimeFac hn0 hr hrn)
  have hqn : (n : ZMod q) = -1 := natCast_eq_neg_one_of_dvd (hn1 ▸ Nat.maxPrimeFac_dvd)
  have h8 : 8 ∣ q + 1 := dvd_trans (dvd_mul_right 8 _) hM
  rw [hqn] at hsq
  exact (ZMod.exists_sq_eq_neg_one_iff.1 hsq) (by omega)

/-- FC `Erdos649.erdos_649.variants.tong`: for every prime `p` there are infinitely many primes
`q` such that no `n` has `P(n) = p` and `P(n + 1) = q`. -/
theorem tong (p : ℕ) (hp : p.Prime) :
    {q : ℕ |
      q.Prime ∧ ¬ ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q}.Infinite := by
  have : NeZero (8 * p !) := ⟨by positivity⟩
  refine (Nat.infinite_setOfPred_prime_and_eq_mod (q := 8 * p !) (a := -1) isUnit_one.neg).mono ?_
  intro q hq
  obtain ⟨hqp, hqM⟩ := hq
  refine ⟨hqp, not_exists_of_dvd hp hqp ?_⟩
  have h0 : ((q + 1 : ℕ) : ZMod (8 * p !)) = 0 := by
    push_cast
    rw [hqM]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).1 h0

/-- FC `Erdos649.erdos_649`: the answer is no; `p = 2`, `q = 31` is a counterexample. -/
theorem not_forall :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := fun h =>
  not_exists_of_dvd (p := 2) (q := 31) Nat.prime_two (by norm_num)
    (by norm_num [Nat.factorial]) (h 2 31 Nat.prime_two (by norm_num) (by norm_num))

end ErdosSwarm.Erdos649
