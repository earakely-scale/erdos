import FormalConjectures.ErdosProblems.«10»
import ErdosSwarm.Erdos16Covering

/-!
# Erdős #10 `variants.two_pows`: infinitely many even numbers are not a prime plus at most two
powers of `2`

FC's `Erdos10.erdos_10.variants.two_pows` (`research solved`) says that infinitely many even `n`
lie outside `sumPrimeAndTwoPows 2`, the numbers `p + 2^a₁ + ⋯ + 2^aⱼ` with `p` prime and `j ≤ 2`
(exponents may repeat).

Proof. Put `x t = 7629217 · (1 + 11184810 · (t + 1))` and `n t = x t + 1`. Then:

* `x t = 7629217 + m · 11184810` with `m = 7629217 · (t + 1)`, so `x t` lies in Erdős's covering
  progression (the accepted `ErdosSwarm.Erdos16.not_eq_two_pow_add_prime`): `x t ≠ 2^k + p` for
  every `k` and every prime `p`.
* `x t` is odd and composite (a product of two factors `> 1`), so `n t` is even.
* `x t ≡ 1 (mod 7)`, while `2^a` and `2^a + 2^b` are never divisible by `7` (`2^a mod 7 ∈ {1,2,4}`).

Suppose `n t = p + s` where `s` is a sum of at most two powers of `2`.
If `p = 2`, then `x t − 1 = s` is `0`, `2^a` or `2^a + 2^b`, impossible modulo `7`.
If `p` is odd, then `s` is odd, so `s = 1` or `s = 1 + 2^b` with `b ≥ 1`. In the first case
`x t = p` is prime, a contradiction; in the second `x t = 2^b + p`, contradicting the covering
progression.
-/

namespace ErdosSwarm.Erdos10

open _root_.Erdos10

/-- `2 ^ a` is `1`, `2` or `4` modulo `7`. -/
theorem two_pow_mod_seven (a : ℕ) : 2 ^ a % 7 = 1 ∨ 2 ^ a % 7 = 2 ∨ 2 ^ a % 7 = 4 := by
  induction a with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> simp [h]

/-- No power of `2` is divisible by `7`. -/
theorem not_seven_dvd_two_pow (a : ℕ) : ¬ 7 ∣ 2 ^ a := by
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases two_pow_mod_seven a with h | h | h <;> omega

/-- No sum of two powers of `2` is divisible by `7`. -/
theorem not_seven_dvd_two_pow_add_two_pow (a b : ℕ) : ¬ 7 ∣ 2 ^ a + 2 ^ b := by
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases two_pow_mod_seven a with h | h | h <;> rcases two_pow_mod_seven b with h' | h' | h' <;>
    omega

/-- The odd composite members of Erdős's covering progression used here. -/
def baseX (t : ℕ) : ℕ := 7629217 * (1 + 11184810 * (t + 1))

/-- The even numbers outside `sumPrimeAndTwoPows 2`. -/
def evenWitness (t : ℕ) : ℕ := baseX t + 1

theorem baseX_eq (t : ℕ) : baseX t = 7629217 + (7629217 * (t + 1)) * 11184810 := by
  unfold baseX; ring

theorem baseX_not_prime (t : ℕ) : ¬ (baseX t).Prime :=
  Nat.not_prime_mul (by norm_num) (by omega)

theorem baseX_mod_seven (t : ℕ) : baseX t % 7 = 1 := by
  unfold baseX; omega

theorem baseX_odd (t : ℕ) : baseX t % 2 = 1 := by
  unfold baseX; omega

theorem baseX_ne_two_pow_add_prime (t k p : ℕ) (hp : p.Prime) : baseX t ≠ 2 ^ k + p := by
  rw [baseX_eq]
  exact ErdosSwarm.Erdos16.not_eq_two_pow_add_prime _ k p hp

theorem baseX_ge (t : ℕ) : 7629217 ≤ baseX t := by
  unfold baseX; omega

/-- The arithmetic core: if `x ≥ 2` is odd, composite, `≡ 1 (mod 7)` and never a power of `2` plus
a prime, then `x + 1` is not a prime plus at most two powers of `2`. -/
theorem succ_not_mem_sumPrimeAndTwoPows (x : ℕ) (hge : 2 ≤ x) (hodd : x % 2 = 1)
    (h7 : x % 7 = 1) (hnp : ¬ x.Prime) (hcov : ∀ k p : ℕ, p.Prime → x ≠ 2 ^ k + p) :
    x + 1 ∉ sumPrimeAndTwoPows 2 := by
  rintro ⟨p, pows, hp, hcard, hsum⟩
  have hcases : pows.card = 0 ∨ pows.card = 1 ∨ pows.card = 2 := by omega
  rcases hp.eq_two_or_odd' with rfl | ⟨r, rfl⟩
  · -- `p = 2`: then `x - 1` is `0`, `2^a` or `2^a + 2^b`, impossible modulo `7`.
    rcases hcases with h0 | h1 | h2
    · rw [Multiset.card_eq_zero.mp h0, Multiset.map_zero, Multiset.sum_zero] at hsum
      omega
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
      rw [Multiset.map_singleton, Multiset.sum_singleton] at hsum
      exact not_seven_dvd_two_pow a (Nat.dvd_of_mod_eq_zero (by omega))
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton] at hsum
      exact not_seven_dvd_two_pow_add_two_pow a b (Nat.dvd_of_mod_eq_zero (by omega))
  · -- `p` odd: the powers of `2` must add up to an odd number.
    rcases hcases with h0 | h1 | h2
    · rw [Multiset.card_eq_zero.mp h0, Multiset.map_zero, Multiset.sum_zero] at hsum
      omega
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
      rw [Multiset.map_singleton, Multiset.sum_singleton] at hsum
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · -- `x = p` would be prime
        rw [pow_zero] at hsum
        exact hnp (by rw [show x = 2 * r + 1 by omega]; exact hp)
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ] at hsum
        omega
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h2
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton] at hsum
      rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [pow_zero] at hsum
        omega
      · -- `x = 2^b + p`
        rw [pow_zero] at hsum
        exact hcov b (2 * r + 1) hp (by omega)
      · -- `x = 2^a + p`
        rw [pow_zero] at hsum
        exact hcov a (2 * r + 1) hp (by omega)
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        rw [pow_succ, pow_succ] at hsum
        omega

/-- `evenWitness t` is even and is not a prime plus at most two powers of `2`. -/
theorem evenWitness_mem (t : ℕ) :
    evenWitness t ∈ {n : ℕ | Even n} \ sumPrimeAndTwoPows 2 := by
  have hodd := baseX_odd t
  have hge := baseX_ge t
  refine ⟨Nat.even_iff.mpr (by unfold evenWitness; omega), ?_⟩
  exact succ_not_mem_sumPrimeAndTwoPows (baseX t) (by omega) hodd (baseX_mod_seven t)
    (baseX_not_prime t) (fun k p hp => baseX_ne_two_pow_add_prime t k p hp)

theorem evenWitness_injective : Function.Injective evenWitness := by
  intro s t h
  simp only [evenWitness, baseX] at h
  omega

/-- Erdős #10, `variants.two_pows`: infinitely many even numbers are not the sum of a prime and
at most two powers of `2`. -/
theorem two_pows : type_of% @_root_.Erdos10.erdos_10.variants.two_pows :=
  Set.infinite_of_injective_forall_mem evenWitness_injective evenWitness_mem

end ErdosSwarm.Erdos10
