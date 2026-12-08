import ErdosSwarm

/-!
Root-import checks for the finite Selberg weights of the #5 prime-pair sieve
(`ErdosSwarm/Erdos5SelbergWeights.lean`, step 2 of thread entry 22078).

For a Mathlib `BoundingSieve` `s` and a natural cutoff `z ≥ 1`, put
`G = ∑_{l ∣ P, l ≤ z} g(l)` with `P = s.prodPrimes` and `g = s.selbergTerms`. The module builds
weights `λ` with `λ 1 = 1`, support on `d ∣ P` with `d ≤ z`, `|λ d| ≤ 1 / ν(d)`, and main term
`1 / G`, both as `s.mainSum (lambdaSquared λ)` and as the quadratic form
`∑_{i, j ∣ P, i, j ≤ z} λ_i λ_j ν(lcm(i, j))`.

This file restates those conclusions token for token. It then checks the cutoff `z = 1`, where
`G = 1` and the weights are the indicator of `1`, and a concrete sieve with `P = 6` and
`ν(p) = 1/2`. With cutoff `z = 4` the divisor `6` exceeds `z`, so `G = 3` instead of the untruncated
`4`, `λ 6 = 0`, `λ 2 = -2/3`, and the main term is `1/3`.
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace CheckSelbergWeights

open ErdosSwarm.Erdos5

-- ### The definitions, written out

example (s : BoundingSieve) (z : ℕ) :
    selbergTruncDenom s z = ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l := rfl

example (s : BoundingSieve) (z d : ℕ) :
    selbergWeight s z d = (s.nu d)⁻¹ * (selbergTruncDenom s z)⁻¹ *
      ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ z,
        (μ (l / d) : ℝ) * μ l * s.selbergTerms l := rfl

-- ### The main statement, restated token for token

example (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧
      (∀ d, ¬ (d ∣ s.prodPrimes ∧ d ≤ z) → w d = 0) ∧
      (∀ d, d ∣ s.prodPrimes → |w d| ≤ 1 / s.nu d) ∧
      s.mainSum (lambdaSquared w) =
        1 / ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l ∧
      ∑ i ∈ s.prodPrimes.divisors with i ≤ z, ∑ j ∈ s.prodPrimes.divisors with j ≤ z,
        w i * w j * s.nu (i.lcm j) =
        1 / ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l :=
  exists_selberg_weights s hz

-- The component statements for the explicit weights.
example (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : selbergWeight s z 1 = 1 :=
  selbergWeight_one hz

example (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z) (hd : d ∣ s.prodPrimes) :
    |selbergWeight s z d| ≤ (s.nu d)⁻¹ :=
  abs_selbergWeight_le hz hd

example (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (selbergWeight s z)) = 1 / selbergTruncDenom s z :=
  mainSum_selbergWeight hz

example (s : BoundingSieve) {z l : ℕ} (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      if l ≤ z then (selbergTruncDenom s z)⁻¹ * ((μ l : ℝ) * s.selbergTerms l) else 0 :=
  sum_nu_mul_selbergWeight hl

-- ### Cutoff `z = 1`: `G = 1`, the weights are the indicator of `1`, the main term is `1`

theorem filter_le_one (s : BoundingSieve) :
    s.prodPrimes.divisors.filter (· ≤ 1) = {1} := by
  ext l
  simp only [mem_filter, Nat.mem_divisors, mem_singleton]
  constructor
  · rintro ⟨⟨hlP, hP⟩, hl1⟩
    have : l ≠ 0 := ne_zero_of_dvd_ne_zero hP hlP
    omega
  · rintro rfl
    exact ⟨⟨one_dvd _, prodPrimes_ne_zero⟩, le_rfl⟩

theorem truncDenom_one (s : BoundingSieve) : selbergTruncDenom s 1 = 1 := by
  rw [selbergTruncDenom, filter_le_one, sum_singleton]
  exact selbergTerms_isMultiplicative.map_one

example (s : BoundingSieve) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, d ≠ 1 → w d = 0) ∧ s.mainSum (lambdaSquared w) = 1 := by
  obtain ⟨w, h1, hsupp, -, hmain, -⟩ := exists_selberg_weights s (le_refl 1)
  refine ⟨w, h1, fun d hd => hsupp d ?_, ?_⟩
  · rintro ⟨hdP, hd1⟩
    have : d ≠ 0 := ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
    omega
  · rw [hmain, ← selbergTruncDenom_def, truncDenom_one, div_one]

example (s : BoundingSieve) {d : ℕ} (hd : d ≠ 1) : selbergWeight s 1 d = 0 := by
  refine selbergWeight_eq_zero fun h => hd ?_
  have : d ≠ 0 := ne_zero_of_dvd_ne_zero prodPrimes_ne_zero h.1
  omega

-- ### A divisor beyond the cutoff: `P = 6`, `ν(p) = 1/2`, `z = 4`

/-- `ν(d) = 2^{-ω(d)}`, multiplicative with `ν(p) = 1/2` at every prime. -/
noncomputable def halfNu : ArithmeticFunction ℝ := prodPrimeFactors fun _ => (1 / 2 : ℝ)

theorem halfNu_prime {p : ℕ} (hp : p.Prime) : halfNu p = 1 / 2 := by
  rw [halfNu, prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]

/-- Sifting by the primes `2` and `3` with density `1/2` at each. The support is empty: only the
weights and the main term are examined here. -/
noncomputable def exSieve : BoundingSieve where
  support := ∅
  prodPrimes := 6
  prodPrimes_squarefree := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := halfNu
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ => by rw [halfNu_prime hp]; norm_num
  nu_lt_one_of_prime := fun p hp _ => by rw [halfNu_prime hp]; norm_num

/-- Every `g(d)` with `d ≠ 0` equals `1` here, since `g(p) = (1/2) / (1 - 1/2) = 1`. -/
theorem exSieve_g {d : ℕ} (hd : d ≠ 0) : exSieve.selbergTerms d = 1 := by
  rw [selbergTerms_apply]
  change halfNu d * ∏ p ∈ d.primeFactors, (1 - halfNu p)⁻¹ = 1
  rw [show halfNu d = ∏ p ∈ d.primeFactors, (1 / 2 : ℝ) from prodPrimeFactors_apply hd,
    ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  rw [halfNu_prime (Nat.prime_of_mem_primeFactors hp)]
  norm_num

theorem exSieve_divisors_trunc : exSieve.prodPrimes.divisors.filter (· ≤ 4) = {1, 2, 3} := by
  change (Nat.divisors 6).filter (· ≤ 4) = {1, 2, 3}
  decide

theorem exSieve_divisors_full : exSieve.prodPrimes.divisors.filter (· ≤ 6) = {1, 2, 3, 6} := by
  change (Nat.divisors 6).filter (· ≤ 6) = {1, 2, 3, 6}
  decide

/-- The divisor `6 > 4` is dropped: `G = g(1) + g(2) + g(3) = 3`. -/
theorem exSieve_truncDenom : selbergTruncDenom exSieve 4 = 3 := by
  rw [selbergTruncDenom, exSieve_divisors_trunc]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
    exSieve_g (by norm_num), exSieve_g (by norm_num), exSieve_g (by norm_num)]
  norm_num

/-- Without truncation (`z = 6`) the denominator is `4`. -/
theorem exSieve_fullDenom : selbergTruncDenom exSieve 6 = 4 := by
  rw [selbergTruncDenom, exSieve_divisors_full]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    exSieve_g (by norm_num), exSieve_g (by norm_num), exSieve_g (by norm_num),
    exSieve_g (by norm_num)]
  norm_num

/-- The weight at the excluded divisor vanishes. -/
example : selbergWeight exSieve 4 6 = 0 :=
  selbergWeight_eq_zero fun h => absurd h.2 (by norm_num)

/-- The weight at `2`, from the definition: `λ_2 = 2 · (1/3) · μ(1) μ(2) g(2) = -2/3`. -/
theorem exSieve_weight_two : selbergWeight exSieve 4 2 = -2 / 3 := by
  have hfilt : exSieve.prodPrimes.divisors.filter (fun l => 2 ∣ l ∧ l ≤ 4) = {2} := by
    change (Nat.divisors 6).filter (fun l => 2 ∣ l ∧ l ≤ 4) = {2}
    decide
  rw [selbergWeight, hfilt, sum_singleton, exSieve_truncDenom, exSieve_g (by norm_num)]
  change (halfNu 2)⁻¹ * (3 : ℝ)⁻¹ * ((μ (2 / 2) : ℝ) * μ 2 * 1) = -2 / 3
  rw [halfNu_prime Nat.prime_two, Nat.div_self (by norm_num), moebius_apply_one,
    moebius_apply_prime Nat.prime_two]
  norm_num

/-- The main term is `1 / G = 1/3`, not the untruncated `1/4`. -/
example : exSieve.mainSum (lambdaSquared (selbergWeight exSieve 4)) = 1 / 3 := by
  rw [mainSum_selbergWeight (by norm_num), exSieve_truncDenom]

example :
    ∑ i ∈ exSieve.prodPrimes.divisors with i ≤ 4, ∑ j ∈ exSieve.prodPrimes.divisors with j ≤ 4,
      selbergWeight exSieve 4 i * selbergWeight exSieve 4 j * exSieve.nu (i.lcm j) = 1 / 3 := by
  rw [quadForm_selbergWeight (by norm_num), exSieve_truncDenom]

-- ### Axioms: only `propext`, `Classical.choice` and `Quot.sound`

#print axioms exists_selberg_weights
#print axioms selbergWeight_one
#print axioms selbergWeight_eq_zero
#print axioms abs_selbergWeight_le
#print axioms sum_nu_mul_selbergWeight
#print axioms mainSum_selbergWeight
#print axioms quadForm_selbergWeight
#print axioms exSieve_truncDenom
#print axioms exSieve_weight_two

end CheckSelbergWeights
