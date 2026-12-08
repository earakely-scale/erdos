import ErdosSwarm.Erdos5LocalRoots
import ErdosSwarm.Erdos5PrimePairWeight
import ErdosSwarm.Erdos5PrimePairSieve
import ErdosSwarm.Erdos5SelbergDenominator
import ErdosSwarm.Erdos5SelbergWeights
import ErdosSwarm.Erdos5WeightedSquare
import ErdosSwarm.Erdos5SelbergCutoff
import Mathlib.NumberTheory.SelbergSieve

/-!
# The prime-pair Selberg sieve: specialization and the finite estimate

For a shift `h`, the local density of `n (n + h) ≡ 0 (mod d)` is
`ν_h(d) = ρ_h(d) / d`, where `ρ_h = rootCount h` is the accepted root count of
`Erdos5LocalRoots`. This file packages `ν_h` as a multiplicative arithmetic function and as
Mathlib's `BoundingSieve` on the product of the odd primes up to `R`
(`primePairSieveModulus R` from `Erdos5SelbergDenominator`), and joins the three sieve
components into the finite prime-pair estimate.

* `primePairNu_isMultiplicative`: `ν_h` is multiplicative (from `rootCount_mul`).
* `primePairNu_inv_le`: `1 / ν_h(d) ≤ d` for every `d ≥ 1`, because `0` is always a root.
* `selbergTerms_primePairSieve`: on divisors of the modulus, Mathlib's Selberg term is the product
  of the factors `ρ_h(p) / (p - ρ_h(p))`, i.e. `primePairSelbergFactor`.
* `sum_selbergTerms_primePairSieve`: the truncated Selberg denominator of the sieve is
  `primePairSelbergDenom h R z`.
* `primePairSieve_nu_lcm`: the density at `lcm i j` is `ρ_h(lcm i j) / lcm i j`, the form used by
  `primePairCount_le_weightedSquare`; `oddPrimorial_eq_primePairSieveModulus` identifies the two
  moduli.
* `primePairCount_le_selberg`: for all `X`, `h > 0` and `R ≥ 2`,
  `primePairCount X h ≤ R + 8 (X + 1) W(h) / log² (R + 1) + R ^ 48`. It combines the Selberg
  weights (`exists_selberg_weights`, level `z = R ^ 8`), the weighted count
  (`primePairCount_le_weightedSquare`) and the denominator bound
  (`log_sq_le_eight_mul_primePairSelbergDenom`).
* `finitePrimePairSieveBound`: hence the hypothesis `FinitePrimePairSieveBound` of
  `Erdos5SelbergCutoff` holds, which gives `PrimePairBound primePairWeight 80001`
  (`primePairBound_primePairWeight`) and the FC statement `erdos_5.variants.erdos_ricci`
  (`erdos_ricci_unconditional`) with no hypotheses.
-/

open Finset

namespace ErdosSwarm.Erdos5

/-- The local density `ν_h(d) = ρ_h(d) / d` of the prime-pair sieve (`0` at `d = 0`). -/
noncomputable def primePairNu (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (rootCount h d : ℝ) / d, by simp⟩

theorem primePairNu_apply (h d : ℕ) : primePairNu h d = (rootCount h d : ℝ) / d := rfl

theorem primePairNu_isMultiplicative (h : ℕ) : (primePairNu h).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2
    ⟨by simp [primePairNu_apply, rootCount_one], ?_⟩
  intro m n hm hn hmn
  simp only [primePairNu_apply, rootCount_mul hm hn hmn, Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

/-- `0` is a root of `x (x + h)` modulo every `d ≥ 1`. -/
theorem one_le_rootCount (h : ℕ) {d : ℕ} (hd : 0 < d) : 1 ≤ rootCount h d := by
  unfold rootCount
  exact Finset.card_pos.2 ⟨0, by simp [hd]⟩

theorem rootCount_prime_le_two (h : ℕ) {p : ℕ} (hp : p.Prime) : rootCount h p ≤ 2 := by
  rw [rootCount_prime hp]
  split_ifs <;> norm_num

theorem primePairNu_inv_le (h : ℕ) {d : ℕ} (hd : 0 < d) : (primePairNu h d)⁻¹ ≤ d := by
  rw [primePairNu_apply, inv_div]
  have : (1 : ℝ) ≤ rootCount h d := by exact_mod_cast one_le_rootCount h hd
  exact div_le_self (by positivity) this

theorem primePairNu_pos (h : ℕ) {d : ℕ} (hd : 0 < d) : 0 < primePairNu h d := by
  rw [primePairNu_apply]
  have : (1 : ℝ) ≤ rootCount h d := by exact_mod_cast one_le_rootCount h hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

theorem primePairNu_lt_one (h : ℕ) {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    primePairNu h p < 1 := by
  rw [primePairNu_apply, div_lt_one (by exact_mod_cast hp.pos)]
  have : rootCount h p < p := (rootCount_prime_le_two h hp).trans_lt h2
  exact_mod_cast this

theorem mem_sieveOddPrimes_iff {p R : ℕ} :
    p ∈ sieveOddPrimes R ↔ (p ≤ R ∧ p.Prime) ∧ 2 < p := by
  simp [sieveOddPrimes, Nat.mem_primesLE]

theorem prime_dvd_primePairSieveModulus_iff {p R : ℕ} (hp : p.Prime) :
    p ∣ primePairSieveModulus R ↔ p ∈ sieveOddPrimes R := by
  constructor
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqp : q.Prime := (mem_sieveOddPrimes_iff.1 hq).1.2
    rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq]
  · exact fun hmem => Finset.dvd_prod_of_mem _ hmem

theorem squarefree_primePairSieveModulus (R : ℕ) : Squarefree (primePairSieveModulus R) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (mem_sieveOddPrimes_iff.1 hp).1.2.squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (mem_sieveOddPrimes_iff.1 hp).1.2
    (mem_sieveOddPrimes_iff.1 hq).1.2).mpr hpq

/-- Every prime factor of a divisor of the sieve modulus is an odd prime `≤ R`. -/
theorem two_lt_of_mem_primeFactors {R d p : ℕ} (hd : d ∣ primePairSieveModulus R)
    (hp : p ∈ d.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact (mem_sieveOddPrimes_iff.1 ((prime_dvd_primePairSieveModulus_iff hpp).1
    ((Nat.dvd_of_mem_primeFactors hp).trans hd))).2

/-- Mathlib's `BoundingSieve` for the prime-pair problem. Only `prodPrimes` and `nu` matter for
the Selberg optimizer; the sifted support is left empty. -/
noncomputable def primePairSieve (h R : ℕ) : BoundingSieve where
  support := ∅
  prodPrimes := primePairSieveModulus R
  prodPrimes_squarefree := squarefree_primePairSieveModulus R
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := primePairNu h
  nu_mult := primePairNu_isMultiplicative h
  nu_pos_of_prime := fun _ hp _ => primePairNu_pos h hp.pos
  nu_lt_one_of_prime := fun _ hp hdvd =>
    primePairNu_lt_one h hp (mem_sieveOddPrimes_iff.1
      ((prime_dvd_primePairSieveModulus_iff hp).1 hdvd)).2

@[simp] theorem primePairSieve_prodPrimes (h R : ℕ) :
    (primePairSieve h R).prodPrimes = primePairSieveModulus R := rfl

@[simp] theorem primePairSieve_nu (h R : ℕ) : (primePairSieve h R).nu = primePairNu h := rfl

/-- The density at an lcm, written with the accepted root count. -/
theorem primePairSieve_nu_lcm (h R i j : ℕ) :
    (primePairSieve h R).nu (i.lcm j) = (rootCount h (i.lcm j) : ℝ) / (i.lcm j : ℕ) := rfl

/-- `1 / ν_h(d) ≤ d` on divisors of the modulus. -/
theorem primePairSieve_nu_inv_le {h R d : ℕ} (hd : d ∣ primePairSieveModulus R) :
    ((primePairSieve h R).nu d)⁻¹ ≤ d :=
  primePairNu_inv_le h (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero
    (squarefree_primePairSieveModulus R).ne_zero))

/-- On divisors of the modulus, Mathlib's Selberg term is the product of the prime-pair
factors `ρ_h(p) / (p - ρ_h(p))`. -/
theorem selbergTerms_primePairSieve {h R d : ℕ} (hd : d ∣ primePairSieveModulus R) :
    (primePairSieve h R).selbergTerms d = ∏ p ∈ d.primeFactors, primePairSelbergFactor h p := by
  rw [BoundingSieve.selbergTerms_apply,
    ← BoundingSieve.prod_primeFactors_nu (s := primePairSieve h R) hd, ← prod_mul_distrib]
  refine prod_congr rfl fun p hpd => ?_
  have hp := Nat.prime_of_mem_primeFactors hpd
  have h2 : (2 : ℝ) < p := by exact_mod_cast two_lt_of_mem_primeFactors hd hpd
  have hρ : (rootCount h p : ℝ) ≤ 2 := by exact_mod_cast rootCount_prime_le_two h hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpr : (p : ℝ) - rootCount h p ≠ 0 := by linarith
  change primePairNu h p * (1 - primePairNu h p)⁻¹ = _
  rw [primePairNu_apply, primePairSelbergFactor, one_sub_div hp0, inv_div, div_mul_div_cancel₀ hp0]

/-- The truncated Selberg denominator of `primePairSieve h R` is `primePairSelbergDenom`. -/
theorem sum_selbergTerms_primePairSieve (h R z : ℕ) :
    ∑ l ∈ (primePairSieve h R).prodPrimes.divisors with l ≤ z,
        (primePairSieve h R).selbergTerms l = primePairSelbergDenom h R z := by
  unfold primePairSelbergDenom
  exact sum_congr rfl fun l hl => selbergTerms_primePairSieve
    (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)

theorem primePairSelbergDenom_pos (h R : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    0 < primePairSelbergDenom h R z := by
  rw [← sum_selbergTerms_primePairSieve]
  refine sum_pos (fun l hl => BoundingSieve.selbergTerms_pos
    (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)) ⟨1, ?_⟩
  simp [mem_filter, hz, (squarefree_primePairSieveModulus R).ne_zero]

/-- The closing arithmetic of the specialization. -/
theorem primePairCount_le_of_quadratic {X h R : ℕ} (hh : 0 < h) (hR : 2 ≤ R) {M : ℝ}
    (hM : M = 1 / primePairSelbergDenom h R (R ^ 8))
    (hcount : (primePairCount X h : ℝ) ≤ R + (X + 1) * M + ((R ^ 8 : ℕ) : ℝ) ^ 6) :
    (primePairCount X h : ℝ) ≤
      (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h / (Real.log ((R : ℝ) + 1)) ^ 2 +
        (R : ℝ) ^ 48 := by
  have hG := primePairSelbergDenom_pos h R (z := R ^ 8) (Nat.one_le_pow _ _ (by omega))
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog : 0 < Real.log ((R : ℝ) + 1) := Real.log_pos (by linarith)
  have hden := log_sq_le_eight_mul_primePairSelbergDenom (R := R) hh hR
  have hM' : M ≤ 8 * primePairWeight h / Real.log ((R : ℝ) + 1) ^ 2 := by
    rw [hM, div_le_div_iff₀ hG (by positivity)]
    linarith
  have hX : (0 : ℝ) ≤ X + 1 := by positivity
  have hpow : ((R ^ 8 : ℕ) : ℝ) ^ 6 = (R : ℝ) ^ 48 := by push_cast; ring
  calc (primePairCount X h : ℝ) ≤ R + (X + 1) * M + ((R ^ 8 : ℕ) : ℝ) ^ 6 := hcount
    _ ≤ R + (X + 1) * (8 * primePairWeight h / Real.log ((R : ℝ) + 1) ^ 2) + (R : ℝ) ^ 48 := by
        rw [hpow]; gcongr
    _ = _ := by ring

/-- The divisors of the sieve modulus up to `z`, the support of the truncated weights. -/
abbrev primePairSieveSupport (R z : ℕ) : Finset ℕ :=
  (primePairSieveModulus R).divisors.filter (· ≤ z)

/-- Assembly from the two remaining sieve components, stated as hypotheses in the form of
their task statements: `hweights` is the Selberg optimizer for `primePairSieve h R` at level
`z = R ^ 8` (weights with `w 1 = 1`, `|w d| ≤ 1 / ν(d)` and quadratic form `1 / G`), and
`hcount` is the finite weighted count for weights with `|w i| ≤ i` on the support. -/
theorem primePairCount_le_of_components {X h R : ℕ} (hh : 0 < h) (hR : 2 ≤ R)
    (hweights : ∃ w : ℕ → ℝ, w 1 = 1 ∧
      (∀ d, d ∣ (primePairSieve h R).prodPrimes → |w d| ≤ ((primePairSieve h R).nu d)⁻¹) ∧
      ∑ i ∈ primePairSieveSupport R (R ^ 8), ∑ j ∈ primePairSieveSupport R (R ^ 8),
          w i * w j * (primePairSieve h R).nu (i.lcm j) =
        1 / ∑ l ∈ (primePairSieve h R).prodPrimes.divisors with l ≤ R ^ 8,
          (primePairSieve h R).selbergTerms l)
    (hcount : ∀ w : ℕ → ℝ, w 1 = 1 → (∀ i ∈ primePairSieveSupport R (R ^ 8), |w i| ≤ i) →
      (primePairCount X h : ℝ) ≤ R + (X + 1) *
        (∑ i ∈ primePairSieveSupport R (R ^ 8), ∑ j ∈ primePairSieveSupport R (R ^ 8),
          w i * w j * (rootCount h (i.lcm j) : ℝ) / (i.lcm j : ℕ)) + ((R ^ 8 : ℕ) : ℝ) ^ 6) :
    (primePairCount X h : ℝ) ≤
      (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h / (Real.log ((R : ℝ) + 1)) ^ 2 +
        (R : ℝ) ^ 48 := by
  obtain ⟨w, hw1, hwnu, hquad⟩ := hweights
  rw [sum_selbergTerms_primePairSieve] at hquad
  refine primePairCount_le_of_quadratic hh hR (M := 1 / primePairSelbergDenom h R (R ^ 8)) rfl ?_
  have hle : ∀ i ∈ primePairSieveSupport R (R ^ 8), |w i| ≤ i := fun i hi =>
    (hwnu i (Nat.dvd_of_mem_divisors (mem_filter.1 hi).1)).trans
      (primePairSieve_nu_inv_le (Nat.dvd_of_mem_divisors (mem_filter.1 hi).1))
  have := hcount w hw1 hle
  simp only [primePairSieve_nu_lcm, ← mul_div_assoc] at hquad
  rwa [hquad] at this

/-- The modulus of `Erdos5WeightedSquare` is the same product of odd primes `≤ R`. -/
theorem oddPrimorial_eq_primePairSieveModulus (R : ℕ) :
    oddPrimorial R = primePairSieveModulus R := by
  unfold oddPrimorial primePairSieveModulus
  congr 1
  ext p
  simp [mem_sieveOddPrimes_iff, and_assoc]

theorem sieveSupport_eq_primePairSieveSupport (R z : ℕ) :
    sieveSupport R z = primePairSieveSupport R z := by
  simp [sieveSupport, primePairSieveSupport, oddPrimorial_eq_primePairSieveModulus]

/-- **The finite prime-pair estimate** at sieve level `z = R ^ 8`, unconditionally: the Selberg
weights of `primePairSieve h R` (`exists_selberg_weights`) in the weighted count
(`primePairCount_le_weightedSquare`), with the denominator bound
(`log_sq_le_eight_mul_primePairSelbergDenom`). -/
theorem primePairCount_le_selberg (X h R : ℕ) (hh : 0 < h) (hR : 2 ≤ R) :
    (primePairCount X h : ℝ) ≤
      (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h / (Real.log ((R : ℝ) + 1)) ^ 2 +
        (R : ℝ) ^ 48 := by
  have hz : 1 ≤ R ^ 8 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨w, hw1, -, hwnu, -, hquad⟩ := exists_selberg_weights (primePairSieve h R) hz
  refine primePairCount_le_of_components hh hR
    ⟨w, hw1, fun d hd => by rw [← one_div]; exact hwnu d hd, hquad⟩ ?_
  intro w' hw1' hle
  rw [← sieveSupport_eq_primePairSieveSupport] at hle ⊢
  exact primePairCount_le_weightedSquare R (R ^ 8) X h hz w' hw1' hle

/-- The hypothesis of `Erdos5SelbergCutoff` holds. -/
theorem finitePrimePairSieveBound : FinitePrimePairSieveBound :=
  fun X h R hh hR => primePairCount_le_selberg X h R hh hR

/-- The fixed-shift prime-pair bound with the constant `80001`, unconditionally. -/
theorem primePairBound_primePairWeight : PrimePairBound primePairWeight 80001 :=
  primePairBound_of_finiteSieveBound finitePrimePairSieveBound

/-- The Formal Conjectures statement `erdos_5.variants.erdos_ricci` (the set of limit points of
normalized prime gaps has positive Lebesgue measure), unconditionally. -/
theorem erdos_ricci_unconditional : type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci :=
  erdos_ricci_of_finiteSieveBound finitePrimePairSieveBound

end ErdosSwarm.Erdos5
