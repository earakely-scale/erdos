import FormalConjectures.ErdosProblems.«955»

/-!
# Proper divisor sums for Erdős problem 955

A composite natural number has a proper divisor at least as large as its square root.
Together with the divisor `1`, this bounds the composite preimages of bounded sets.
-/

namespace ErdosSwarm.Erdos955

open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- The upstream aliquot sum is the sum over the proper divisors. -/
theorem s_eq_sum_properDivisors (n : ℕ) : s n = ∑ d ∈ n.properDivisors, d := by
  rw [_root_.Erdos955.s, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]

theorem s_prime {p : ℕ} (hp : p.Prime) : s p = 1 := by
  rw [s_eq_sum_properDivisors, Nat.properDivisors_eq_singleton_one_iff_prime.mpr hp,
    Finset.sum_singleton]

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = 1 + p := by
  simpa [add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)

theorem s_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    s (p * q) = p + q + 1 := by
  rw [_root_.Erdos955.s,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).mpr hne),
    sigma_one_prime hp, sigma_one_prime hq]
  have h : (1 + p) * (1 + q) = (p + q + 1) + p * q := by ring
  rw [h, Nat.add_sub_cancel]

theorem sqrt_lt_s {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime) : n.sqrt < s n := by
  have hnpos : 0 < n := by omega
  have hmin := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨d, hprod⟩ := Nat.minFac_dvd n
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hnpos.ne' (by simpa [h] using hprod)
  have hmin_le : n.minFac ≤ d := by
    have hsq : n.minFac * n.minFac ≤ n.minFac * d :=
      (by simpa only [pow_two] using Nat.minFac_sq_le_self hnpos hcomp :
        n.minFac * n.minFac ≤ n).trans_eq hprod
    exact Nat.le_of_mul_le_mul_left hsq hmin.pos
  have hd : 1 < d := hmin.one_lt.trans_le hmin_le
  have hdlt : d < n := by
    calc
      d = 1 * d := (one_mul d).symm
      _ < n.minFac * d := Nat.mul_lt_mul_of_pos_right hmin.one_lt hdpos
      _ = n := hprod.symm
  have hdsqrt : n.sqrt ≤ d := by
    by_contra! h
    have hsq := Nat.sqrt_le n
    exact (not_lt_of_ge hsq) <| calc
      n = n.minFac * d := hprod
      _ ≤ d * d := Nat.mul_le_mul_right d hmin_le
      _ < d * n.sqrt := Nat.mul_lt_mul_of_pos_left h hdpos
      _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ h.le
  have hsubset : ({1, d} : Finset ℕ) ⊆ n.properDivisors := by
    refine Finset.insert_subset_iff.mpr ⟨Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr
      (Nat.mem_properDivisors.mpr ⟨⟨n.minFac, by simpa [mul_comm] using hprod⟩, hdlt⟩)
  have hsum := Finset.sum_le_sum_of_subset hsubset (f := id)
  rw [Finset.sum_insert (by simpa using hd.ne), Finset.sum_singleton] at hsum
  rw [s_eq_sum_properDivisors]
  simpa using (lt_of_lt_of_le (Nat.lt_succ_of_le hdsqrt) (by simpa [add_comm] using hsum))

/-- The preimage of a bounded set lies in the primes together with a bounded interval.
The cutoff includes `1` because `s 1 = 0`. -/
theorem preimage_subset_primes_union_Iic {A : Set ℕ} {M : ℕ} (hA : A ⊆ Set.Iic M) :
    {n | s n ∈ A} ⊆ {n | n.Prime} ∪ Set.Iic (max 1 (M ^ 2)) := by
  intro n hn
  by_cases hp : n.Prime
  · exact Or.inl hp
  right
  change n ≤ max 1 (M ^ 2)
  by_cases hlarge : 1 < n
  · have hs : s n ≤ M := hA hn
    exact (Nat.sqrt_lt'.mp ((sqrt_lt_s hlarge hp).trans_le hs)).le.trans (le_max_right _ _)
  · exact (Nat.le_of_not_gt hlarge).trans (le_max_left _ _)

/-- For a positive cutoff the preimage bound uses the interval up to `M ^ 2`. -/
theorem preimage_subset_primes_union_Iic_sq {A : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hA : A ⊆ Set.Iic M) : {n | s n ∈ A} ⊆ {n | n.Prime} ∪ Set.Iic (M ^ 2) := by
  simpa only [max_eq_right (Nat.one_le_pow 2 M hM)] using preimage_subset_primes_union_Iic hA

end ErdosSwarm.Erdos955
