# Erdős #396 for k ≤ 11

FC `erdos_396` (`FormalConjectures/ErdosProblems/396.lean`, line 37) asks whether for every
`k` there is an `n` with `n (n − 1) ⋯ (n − k) ∣ C(2n, n)`, stated as
`∀ k : ℕ, ∃ n : ℕ, descFactorial n (k + 1) ∣ centralBinom n`. FC marks it `research open`.

## Lean-checked

`ErdosSwarm/Erdos396Small.lean`, theorem `erdos_396_le_11`: the FC statement with the extra
hypothesis `k ≤ 11`. There is no `native_decide`, and the axioms are `propext`,
`Classical.choice` and `Quot.sound`.

| k | witness n | prime powers in `descFactorial n (k + 1)` | `B` |
|---|-----------|------|-----|
| 0 | 1 | (direct `decide +kernel`) | |
| 1 | 2 | (direct `decide +kernel`) | |
| 2 | 2480 | 8 | 13 |
| 3 | 8178 | 11 | 14 |
| 4 | 45153 | 14 | 17 |
| 5 | 3648841 | 19 | 23 |
| 6 | 7979090 | 22 | 24 |
| 7 | 101130029 | 27 | 28 |
| 8 | 339949252 | 28 | 30 |
| 9 | 17609764994 | 36 | 36 |
| 10 | 17609764994 | 39 | 36 |
| 11 | 1070858041585 | 45 | 41 |

The theorem for case `k` is `case_k`. The method is Kummer's theorem (Mathlib's `padicValNat_choose`):

- `pow_dvd_centralBinom`: if `p` is prime, `0 < n`, `2n < 2 ^ B`, and adding `n` to itself in
  base `p` has at least `e` carries among the digits `1, …, B − 1` (the Finset count
  `#{i ∈ Ico 1 B | p ^ i ≤ n % p ^ i + n % p ^ i}`), then `p ^ e ∣ centralBinom n`. Here
  `log p (2n) < B` follows from `2n < 2 ^ B ≤ p ^ B`.
- `list_prod_dvd`: a product of pairwise coprime divisors of `c` divides `c` (induction on
  the list, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`).
- In each `case_k` (k ≥ 2), `decide +kernel` writes `descFactorial n (k + 1)` as a literal
  product of prime powers and checks they are pairwise coprime. `norm_num` proves each base
  prime (the largest is 1335371), and `decide +kernel` counts the carries.

The whole module elaborates in about 12 s. The `(2n)!` route this file used for k ≤ 4 timed
out in the kernel at k = 5. The fixture `CheckSmall.lean` restates the FC body token for token,
checks it against `type_of% Erdos396.erdos_396` by `rfl`, applies the theorem with `k ≤ 11`
added, and pins the axioms.

## Computation only (not Lean-checked)

`python3 -I experiments/erdos396/small/check.py ErdosSwarm/Erdos396Small.lean` (standard library
only, about 1 s) parses the module and checks:

- every witness, via Legendre's formula for `v_p(C(2n, n))` (and with `math.comb` for n ≤ 10⁵);
- that `erdos_396_le_11` uses the same witnesses;
- the Kummer data of every case. The listed prime powers multiply to `descFactorial n (k + 1)`,
  the bases are distinct primes, `2n < 2 ^ B`, and each carry count is at least the exponent.
  The count also equals the Legendre valuation.

It also checks that each witness for k ≤ 4 is the least such `n`. For k ≥ 5 the witnesses were
found by computation and their minimality is not checked here. Neither is needed for the theorem.
`17609764994` serves both k = 9 and k = 10. `1070858041585` works for k = 11 but not k = 12,
so k = 12 needs a new witness.
