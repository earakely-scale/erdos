import Mathlib

/-!
# The size of the main term in the Singer unit sieve

For Erdős #30 take the Singer modulus m = q² + q + 1. Each prime p dividing m
is 3 or is 1 modulo 3. To compare the sieve density with the number of
squarefree divisors, we take sixth powers and bound the contribution of
each p ≥ 71 by p. Only nine primes can cost more.
-/

namespace ErdosSwarm.Erdos30

open Finset

private theorem singer_prime_mod_three {q p : ℕ} (hp : p ∈ (q^2+q+1).primeFactors) :
    p = 3 ∨ p % 3 = 1 := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hp'⟩
  have he : (q : ZMod p)^2 + q + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mem_primeFactors hp)
  have h3 : (q : ZMod p)^3 = 1 := by linear_combination ((q : ZMod p) - 1) * he
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3) with h | h
  · left
    have ht : (3 : ZMod p) = 0 := by
      rw [orderOf_eq_one_iff.mp h] at he
      linear_combination he
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using ht)
    exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp hd
  · right
    have hq : (q : ZMod p) ≠ 0 := by
      intro hz
      simp [hz] at he
    have hd := ZMod.orderOf_dvd_card_sub_one hq
    rw [h] at hd
    have := hp'.two_le
    omega

private def small : Finset ℕ := {3,7,13,19,31,37,43,61,67}

private theorem small_or_large {q p : ℕ} (hp : p ∈ (q^2+q+1).primeFactors) :
    p ∈ small ∨ 71 ≤ p := by
  by_cases h : p < 71
  · have check : ∀ i : Fin 71, i.val.Prime → i.val = 3 ∨ i.val % 3 = 1 → i.val ∈ small :=
      by decide
    exact Or.inl (check ⟨p,h⟩ (Nat.prime_of_mem_primeFactors hp) (singer_prime_mod_three hp))
  exact Or.inr (le_of_not_gt h)

private noncomputable def cost (p : ℕ) : ℝ := (2 / (1 - 1 / (p : ℝ)))^6 / p

private theorem cost_large {p : ℕ} (hp : 71 ≤ p) : cost p ≤ 1 := by
  have h : (71 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 / (p : ℝ) ≤ 1 / 71 := one_div_le_one_div_of_le (by norm_num) h
  rw [cost, div_le_iff₀ (by linarith : 0 < (p : ℝ))]
  calc
    _ ≤ (2 / (1 - 1 / 71 : ℝ))^6 := by
      have hpos : 0 < 1 - 1 / (p : ℝ) := by linarith
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ ≤ 1 * (p : ℝ) := by linarith

private theorem cost_small : (∏ p ∈ small, max 1 (cost p)) ≤ 4000000 := by
  norm_num [small, cost, max_def]

private theorem prod_cost_bound (q : ℕ) :
    ∏ p ∈ (q^2+q+1).primeFactors, cost p ≤ 4000000 := by
  let P := (q^2+q+1).primeFactors
  have hn (p : ℕ) : 0 ≤ cost p := by unfold cost; positivity
  calc
    _ ≤ ∏ p ∈ P, max 1 (cost p) :=
      prod_le_prod (fun p _ => hn p) (fun _ _ => le_max_right _ _)
    _ = ∏ p ∈ P with p ∈ small, max 1 (cost p) := by
      symm
      refine prod_filter_of_ne fun p hp he => ?_
      exact (small_or_large hp).resolve_right fun h => he (max_eq_left (cost_large h))
    _ ≤ ∏ p ∈ small, max 1 (cost p) :=
      prod_le_prod_of_subset_of_one_le (fun _ hp => (mem_filter.mp hp).2)
        (fun p _ => (hn p).trans (le_max_right _ _)) (fun _ _ _ => le_max_left _ _)
    _ ≤ _ := cost_small

/-- The number of squarefree divisors divided by the sieve density has
sixth power at most four million times the modulus. -/
theorem unit_sieve_sixth (q : ℕ) :
    let m : ℕ := q^2+q+1
    ((2 : ℝ)^m.primeFactors.card / ∏ p ∈ m.primeFactors, (1 - 1 / (Nat.cast p : ℝ)))^6 ≤
      4000000 * (m : ℝ) := by
  let m : ℕ := q^2+q+1
  let P := m.primeFactors
  have hp (p : ℕ) (h : p ∈ P) : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have h := prod_cost_bound q
  change ∏ p ∈ P, (2 / (1 - 1 / (p : ℝ)))^6 / p ≤ 4000000 at h
  rw [prod_div_distrib, prod_pow, prod_div_distrib, prod_const, div_le_iff₀ (prod_pos hp)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) m.prod_primeFactors_dvd)

/-- Beyond this threshold twice the discrepancy allowance is strictly
smaller than the expected count for a set of q+1 exponents. -/
theorem twice_unit_sieve_error_lt (q : ℕ) (hq : 2^28 ≤ q) :
    let m : ℕ := q^2+q+1
    2 * 2^m.primeFactors.card * Real.sqrt q <
      (q + 1 : ℝ) * ∏ p ∈ m.primeFactors, (1 - 1 / (Nat.cast p : ℝ)) := by
  let m : ℕ := q^2+q+1
  let P := m.primeFactors
  let δ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
  have hδ : 0 < δ := by
    refine prod_pos fun p hp => ?_
    have h : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have h : (2 : ℝ)^28 ≤ q := by exact_mod_cast hq
  have hm : (m : ℝ) ≤ (q + 1 : ℝ)^2 := by
    unfold m
    push_cast
    nlinarith
  change 2 * 2^P.card * Real.sqrt q < (q+1 : ℝ) * δ
  rw [← div_lt_iff₀ hδ, mul_right_comm, mul_div_assoc]
  apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
  rw [mul_pow, mul_pow, show Real.sqrt q ^ 6 = (q : ℝ)^3 by
    rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  calc
    _ ≤ (2^6 * (q : ℝ)^3) * (4000000 * (q + 1 : ℝ)^2) :=
      mul_le_mul_of_nonneg_left ((unit_sieve_sixth q).trans
        (mul_le_mul_of_nonneg_left hm (by norm_num))) (by positivity)
    _ ≤ (2^6 * (q + 1 : ℝ)^3) * (4000000 * (q + 1 : ℝ)^2) := by gcongr; linarith
    _ = 256000000 * (q + 1 : ℝ)^5 := by ring
    _ < (q + 1 : ℝ) * (q + 1 : ℝ)^5 :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = _ := by ring

end ErdosSwarm.Erdos30
