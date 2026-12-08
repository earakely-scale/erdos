import ErdosSwarm

/-!
Root-import checks for the local root counts `ρ_h(d)` and the prefix error of the pair sieve
(`ErdosSwarm/Erdos5LocalRoots.lean`).

Link to the conditional arithmetic input: the accepted `erdos_ricci_of_sieveBound` assumes a sieve
bound on the normalized gap distribution, and the reduction step for it assumes an upper bound on
the number of `p ≤ X` with `p` and `p + h` prime. A Selberg sieve for that count sifts `n < X` by
`d ∣ n (n + h)`. Its local densities are `ρ_h(d) / d` and its remainders are bounded by `ρ_h(d)`.
Those two facts are what this file checks. No prime-pair estimate is assumed or proved.
-/

open Finset

namespace CheckLocalRoots

open ErdosSwarm.Erdos5

-- ### The definitions, written out

example (h d : ℕ) : rootCount h d = ((Finset.range d).filter fun x => d ∣ x * (x + h)).card :=
  rfl

example (h d X : ℕ) : pairCount h d X = ((Finset.range X).filter fun n => d ∣ n * (n + h)).card :=
  rfl

-- ### The two main statements, restated token for token

/-- The product formula for squarefree `d`. -/
example {h d : ℕ} (hd : Squarefree d) :
    rootCount h d = ∏ p ∈ d.primeFactors, if p ∣ h then 1 else 2 :=
  rootCount_eq_prod hd

/-- The real discrepancy bound for every positive `d`. -/
example {h d : ℕ} (hd : 0 < d) (X : ℕ) :
    |(pairCount h d X : ℝ) - X * rootCount h d / d| ≤ rootCount h d :=
  abs_pairCount_sub_le hd X

-- ### `d = 1`

example (h : ℕ) : rootCount h 1 = 1 := rootCount_one h

example (h : ℕ) : rootCount h 1 = ∏ p ∈ (1 : ℕ).primeFactors, if p ∣ h then 1 else 2 :=
  rootCount_eq_prod squarefree_one

/-- With `d = 1` every `n < X` is counted. -/
example (h X : ℕ) : |(pairCount h 1 X : ℝ) - X * rootCount h 1 / (1 : ℕ)| ≤ rootCount h 1 :=
  abs_pairCount_sub_le one_pos X

-- ### `h = 0`: only the root `0`, so `ρ_0(d) = 1` for squarefree `d`

example {d : ℕ} (hd : Squarefree d) : rootCount 0 d = 1 := by
  rw [rootCount_eq_prod hd]
  simp

example : rootCount 0 6 = 1 := by decide

/-- Without squarefreeness the product formula can fail: `ρ_0(4) = 2` (roots `0` and `2`). -/
example : rootCount 0 4 = 2 := by decide

-- ### The prime `2`, for odd and even `h`

example : rootCount 3 2 = 2 := by
  rw [rootCount_prime Nat.prime_two]
  decide

example : rootCount 4 2 = 1 := by
  rw [rootCount_prime Nat.prime_two]
  decide

example : rootCount 3 2 = 2 ∧ rootCount 4 2 = 1 := by decide

-- ### A composite: `d = 15`, `h = 3`, where `ρ = 1 · 2 = 2`

theorem primeFactors_fifteen : Nat.primeFactors 15 = {3, 5} := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  rfl

theorem squarefree_fifteen : Squarefree 15 := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, Nat.prime_three.prime.squarefree, Nat.prime_five.prime.squarefree⟩

/-- Through the product formula. -/
example : rootCount 3 15 = 2 := by
  rw [rootCount_eq_prod squarefree_fifteen, primeFactors_fifteen]
  decide

/-- Through multiplicativity on the coprime factors `3` and `5`. -/
example : rootCount 3 15 = 2 := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, rootCount_mul (by norm_num) (by norm_num) (by norm_num),
    rootCount_prime Nat.prime_three, rootCount_prime Nat.prime_five]
  decide

/-- By direct enumeration: the roots are `0` and `12`. -/
example : rootCount 3 15 = 2 := by decide

example : ((Finset.range 15).filter fun x => 15 ∣ x * (x + 3)) = {0, 12} := by decide

-- ### Prefix counts: an incomplete period and whole periods

/-- An incomplete period: `n < 20` with `15 ∣ n (n + 3)` are `0, 12, 15`. -/
example : pairCount 3 15 20 = 3 := by decide

/-- The bound at `X = 20`: `|3 - 20 · 2 / 15| = 1/3 ≤ 2`. -/
example : |(pairCount 3 15 20 : ℝ) - (20 : ℕ) * rootCount 3 15 / (15 : ℕ)| ≤ rootCount 3 15 :=
  abs_pairCount_sub_le (by norm_num) 20

example : |(pairCount 3 15 20 : ℝ) - (20 : ℕ) * rootCount 3 15 / (15 : ℕ)| = 1 / 3 := by
  have h1 : pairCount 3 15 20 = 3 := by decide
  have h2 : rootCount 3 15 = 2 := by decide
  rw [h1, h2]
  norm_num [abs_of_pos]

/-- Whole periods: on `3` periods of `15` the count is exactly `3 · ρ = 6`, with zero error. -/
example : pairCount 3 15 (3 * 15) = 3 * rootCount 3 15 := pairCount_mul 3 15 3

example : pairCount 3 15 45 = 6 := by decide

example (h d q : ℕ) (hd : 0 < d) :
    (pairCount h d (q * d) : ℝ) - (q * d : ℕ) * rootCount h d / d = 0 := by
  rw [pairCount_mul]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

#print axioms rootCount_eq_prod
#print axioms rootCount_mul
#print axioms rootCount_prime
#print axioms abs_pairCount_sub_le
#print axioms pairCount_mul

end CheckLocalRoots
