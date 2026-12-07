import FormalConjectures.ErdosProblems.«10»

/-!
# Erdős Problem 10: Grechuk's example `1117175146 ∉ sumPrimeAndTwoPows 3`

FC's `Erdos10.erdos_10.variants.grechuk_example` (`research solved`, unproved upstream) says
that `N = 1117175146` is not a prime plus at most three powers of `2` (with repetition).

Proof. Suppose `N = p + 2^a₁ + ⋯ + 2^aⱼ` with `p` prime and `j ≤ 3`. Each `2^aᵢ ≤ N < 2^31`, so
every exponent is at most `30`. For each of the finitely many exponent tuples, the kernel checks
(`decide +kernel`) that `N − s` (where `s` is the power sum) is either `< 2` or has a divisor `d`
from `witnessPrimes` with `d < N − s`. The largest witness needed is `19391`. Then `d ∣ p` with
`2 ≤ d < p`, which contradicts primality.

`witnessPrimes` lists the smallest prime factor of every `N − s`. It doesn't matter that its
entries are prime: the argument only uses `2 ≤ d`.
-/

namespace ErdosSwarm.Erdos10

open _root_.Erdos10

/-- Grechuk's number. -/
abbrev grechukN : ℕ := 1117175146

/-- Divisor witnesses: the smallest prime factors of the numbers `N − s`. -/
def witnessPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47, 59, 61, 73, 79, 89, 97, 101, 103, 107, 131, 163,
    199, 211, 229, 257, 379, 547, 659, 877, 1381, 1481, 1699, 2099, 7283, 7703, 19391]

theorem two_le_of_mem_witnessPrimes {d : ℕ} (hd : d ∈ witnessPrimes) : 2 ≤ d := by
  have h : witnessPrimes.all (fun d => 2 ≤ d) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 h d hd)

/-- `m` has a divisor `d` from `witnessPrimes` with `d < m`. -/
def hasWitness (m : ℕ) : Bool := witnessPrimes.any fun d => d < m && m % d == 0

/-- `N − s` is not prime: either `N < s + 2`, or `N − s` has a witness divisor. -/
def ok (s : ℕ) : Bool := decide (grechukN < s + 2) || hasWitness (grechukN - s)

/-- Zero powers of `2`. -/
theorem ok_zero : ok 0 = true := by decide +kernel

/-- One power of `2`, exponent `≤ 30`. -/
theorem ok_one : ((List.range 31).all fun a => ok (2 ^ a)) = true := by decide +kernel

/-- Two powers of `2`, exponents `≤ 30`. -/
theorem ok_two :
    ((List.range 31).all fun a => (List.range 31).all fun b => ok (2 ^ a + 2 ^ b)) = true := by
  decide +kernel

/-- Three powers of `2`, exponents `≤ 30`. -/
theorem ok_three :
    ((List.range 31).all fun a => (List.range 31).all fun b =>
      (List.range 31).all fun c => ok (2 ^ a + (2 ^ b + 2 ^ c))) = true := by
  decide +kernel

/-- If `ok s` holds, `N − s` is not a prime. -/
theorem not_prime_of_ok {s p : ℕ} (hs : ok s = true) (hp : p.Prime) (hsum : p + s = grechukN) :
    False := by
  have h2 := hp.two_le
  unfold ok at hs
  rcases Bool.or_eq_true_iff.1 hs with h | h
  · have := of_decide_eq_true h
    omega
  · obtain ⟨d, hd, hdp⟩ := List.any_eq_true.1 h
    have hpN : grechukN - s = p := by omega
    rw [hpN, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hdp
    have hd2 := two_le_of_mem_witnessPrimes hd
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdp.2) with h1 | h1 <;> omega

/-- Every exponent in a representation of `N` is at most `30`. -/
theorem lt_31_of_mem {pows : Multiset ℕ} {p : ℕ} (hsum : p + (pows.map (2 ^ ·)).sum = grechukN)
    {e : ℕ} (he : e ∈ pows) : e < 31 := by
  have h1 : 2 ^ e ≤ (pows.map (2 ^ ·)).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (2 ^ ·) he)
  by_contra! h
  have h2 : 2 ^ 31 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
  have hN : grechukN = 1117175146 := rfl
  norm_num at h2
  omega

/-- FC's `erdos_10.variants.grechuk_example`. -/
theorem grechuk_example : 1117175146 ∉ sumPrimeAndTwoPows 3 := by
  rintro ⟨p, pows, hp, hcard, hsum⟩
  have hlt := fun {e} (he : e ∈ pows) => lt_31_of_mem hsum he
  refine not_prime_of_ok (s := (pows.map (2 ^ ·)).sum) ?_ hp hsum
  interval_cases hc : Multiset.card pows
  · rw [Multiset.card_eq_zero.1 hc]
    exact ok_zero
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc
    simp only [Multiset.mem_singleton, forall_eq] at hlt
    simpa using List.all_eq_true.1 ok_one a (List.mem_range.2 hlt)
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hc
    have ha := hlt (e := a) (by simp)
    have hb := hlt (e := b) (by simp)
    have h := List.all_eq_true.1 (List.all_eq_true.1 ok_two a (List.mem_range.2 ha)) b
      (List.mem_range.2 hb)
    simpa using h
  · obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hc
    have ha := hlt (e := a) (by simp)
    have hb := hlt (e := b) (by simp)
    have hc' := hlt (e := c) (by simp)
    have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok_three a
      (List.mem_range.2 ha)) b (List.mem_range.2 hb)) c (List.mem_range.2 hc')
    simpa using h

end ErdosSwarm.Erdos10
