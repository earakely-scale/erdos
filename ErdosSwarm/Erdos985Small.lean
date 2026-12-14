import Mathlib

/-!
# Erdős Problem 985 for `p < 100`: a prime primitive root below `p`

Formal Conjectures' `Erdos985.erdos_985` (FC `985.lean`, line 44) asks for every odd prime `p` a
prime `q < p` with `orderOf (q : ZMod p) = p - 1`. Its docstring (FC `985.lean`, line 40) says
that "a finite computation covers the odd primes `p ≤ 2791`". This file proves that computation
for `p < 100` only, so it is a **partial result** and has no `Results` entry.

`orderOf_eq_of_check` is `orderOf_eq_of_pow_and_pow_div_prime` with the prime divisors `r` of
`n` bounded by `r < n + 1`, which makes the side condition decidable. For each odd prime
`p < 100` one of `q ∈ {2, 3, 5, 7}` works: the least prime primitive root is `5` for
`p = 23, 47, 73, 97`, `7` for `p = 41, 71`, and `2` or `3` otherwise. The proof tries
`2, 3, 5, 7` in turn, and `decide +kernel` checks the powers in `ZMod p`.
-/

namespace ErdosSwarm.Erdos985

/-- `orderOf_eq_of_pow_and_pow_div_prime`, with the prime divisors `r ∣ n` bounded by
`r < n + 1`. -/
theorem orderOf_eq_of_check {m n : ℕ} (x : ZMod m) (hn : 0 < n) (hx : x ^ n = 1)
    (hd : ∀ r < n + 1, r.Prime → r ∣ n → x ^ (n / r) ≠ 1) : orderOf x = n :=
  orderOf_eq_of_pow_and_pow_div_prime hn hx fun r hr hrn =>
    hd r (Nat.lt_succ_of_le (Nat.le_of_dvd hn hrn)) hr hrn

/-- The decidable check behind one witness: `x ^ n = 1`, and `x ^ (n / r) ≠ 1` for every
divisor `1 < r ≤ n` of `n` (prime or not). -/
private theorem orderOf_eq_of_check' {m n : ℕ} (x : ZMod m) (hn : 0 < n) (hx : x ^ n = 1)
    (hd : ∀ r < n + 1, r ∣ n → 1 < r → x ^ (n / r) ≠ 1) : orderOf x = n :=
  orderOf_eq_of_check x hn hx fun r hr hrp hrn => hd r hr hrn hrp.one_lt

/-- Every odd prime `p < 100` has a prime primitive root `q < p`. -/
theorem exists_prime_primitive_root_of_lt_hundred :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p < 100 →
      ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  intro p hp hp2 hlt
  interval_cases p <;>
    first
    | exact absurd rfl hp2
    | (norm_num at hp; done)
    | (refine ⟨2, Nat.prime_two, by norm_num, orderOf_eq_of_check' _ (by norm_num) ?_ ?_⟩ <;>
        decide +kernel)
    | (refine ⟨3, Nat.prime_three, by norm_num, orderOf_eq_of_check' _ (by norm_num) ?_ ?_⟩ <;>
        decide +kernel)
    | (refine ⟨5, Nat.prime_five, by norm_num, orderOf_eq_of_check' _ (by norm_num) ?_ ?_⟩ <;>
        decide +kernel)
    | (refine ⟨7, by norm_num, by norm_num, orderOf_eq_of_check' _ (by norm_num) ?_ ?_⟩ <;>
        decide +kernel)

end ErdosSwarm.Erdos985
