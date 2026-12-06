import ErdosSwarm.Erdos955FewPrimeFactors

/-!
# The positive-density image variant of Erdős #955

For distinct odd primes `p, q`, the aliquot sum of `p * q` is `p + q + 1`.
Assuming the even integers with no binary Goldbach representation have natural
density zero, these aliquot sums have density `1/2`. The even integers whose
only representations use equal primes lie among the doubles of primes.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- Even integers with no representation as a sum of two primes, allowing equal primes. -/
def goldbachExceptions : Set ℕ :=
  {m | Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q}

/-- Sums of two distinct odd primes. -/
def distinctOddPrimeSums : Set ℕ :=
  {m | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p + q}

/-- The aliquot images of distinct odd semiprimes are exactly the successors of
the sums of two distinct odd primes. -/
theorem image_s_distinctOddSemiprimes :
    s '' distinctOddSemiprimes = Nat.succ '' distinctOddPrimeSums := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, q, hp, hq, hpo, hqo, hpq, rfl⟩, rfl⟩
    exact ⟨p + q, ⟨p, q, hp, hq, hpo, hqo, hpq, rfl⟩, (s_mul_prime hp hq hpq).symm⟩
  · rintro ⟨_, ⟨p, q, hp, hq, hpo, hqo, hpq, rfl⟩, rfl⟩
    exact ⟨p * q, ⟨p, q, hp, hq, hpo, hqo, hpq, rfl⟩, s_mul_prime hp hq hpq⟩

/-- If a representable even integer has no representation by distinct odd
primes, it is twice a prime. This includes `4 = 2 + 2`. -/
theorem eq_two_mul_prime_of_notMem_distinctOddPrimeSums {m : ℕ} (hm : Even m)
    (hrep : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q) (hmiss : m ∉ distinctOddPrimeSums) :
    ∃ p : ℕ, p.Prime ∧ m = 2 * p := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hrep
  have hpar := Nat.even_add'.mp hm
  by_cases hpo : Odd p
  · by_cases hpq : p = q
    · exact ⟨p, hp, by omega⟩
    · exact (hmiss ⟨p, q, hp, hq, hpo, hpar.mp hpo, hpq, rfl⟩).elim
  · have hp2 := hp.eq_two_or_odd'.resolve_right hpo
    have hq2 := hq.eq_two_or_odd'.resolve_right (mt hpar.mpr hpo)
    exact ⟨2, Nat.prime_two, by omega⟩

/-- Every odd number missed by the image follows either a Goldbach exception
or a double of a prime. -/
theorem odd_sdiff_image_s_distinctOddSemiprimes_subset :
    {y : ℕ | Odd y} \ (s '' distinctOddSemiprimes) ⊆
      Nat.succ '' (goldbachExceptions ∪ {m : ℕ | ∃ p : ℕ, p.Prime ∧ m = 2 * p}) := by
  rw [image_s_distinctOddSemiprimes]
  rintro (_ | m) ⟨hy, hmiss⟩
  · exact (Nat.not_odd_zero hy).elim
  · have hm : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hy)
    refine ⟨m, ?_, rfl⟩
    by_cases hrep : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q
    · exact Or.inr (eq_two_mul_prime_of_notMem_distinctOddPrimeSums hm hrep
        (fun h => hmiss ⟨m, h, rfl⟩))
    · exact Or.inl ⟨hm, hrep⟩

/-- Removing the successor from every value below a strict cutoff gives an
injection into the unshifted set below the same cutoff. -/
theorem hasDensity_zero_image_succ {A : Set ℕ} (hA : A.HasDensity 0) :
    (Nat.succ '' A).HasDensity 0 := by
  refine tendsto_const_nhds.squeeze hA (fun X => by positivity) fun X => ?_
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  rw [Nat.cast_le, ← Set.image_inter_preimage, Set.ncard_image_of_injective _ Nat.succ_injective]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right A fun _ hx => Nat.lt_of_succ_lt hx)
    ((Set.finite_Iio X).inter_of_right A)

private theorem hasDensity_odd : {y : ℕ | Odd y}.HasDensity (1 / 2) := by
  have hper : Function.Periodic (Odd : ℕ → Prop) 2 := fun n => propext (by simp [Nat.odd_iff])
  have hcount : Nat.count Odd 2 = 1 := by decide
  simpa only [hcount, Nat.cast_one, Nat.cast_ofNat] using
    ErdosSwarm.Erdos929.hasDensity_of_periodic (by decide : 0 < 2) hper

/-- If almost all even integers are sums of two primes, the image of the
distinct odd semiprimes under the aliquot sum has natural density one half. -/
theorem hasDensity_image_s_distinctOddSemiprimes (hE : goldbachExceptions.HasDensity 0) :
    (s '' distinctOddSemiprimes).HasDensity (1 / 2 : ℝ) := by
  let D := {m : ℕ | ∃ p : ℕ, p.Prime ∧ m = 2 * p}
  have hD : D.HasDensity 0 := by
    apply HasBuckDensityZero.hasDensity_zero
    apply (hasBuckDensityZero_card_primeFactors_le 2).mono
    rintro _ ⟨p, hp, rfl⟩
    exact card_primeFactors_mul_primes_le_two Nat.prime_two hp
  have hU : (goldbachExceptions ∪ D).HasDensity 0 := by
    apply tendsto_const_nhds.squeeze _ (fun X => by positivity)
      (partialDensity_le_add_of_subset_union (B := goldbachExceptions) (E := D) Set.Subset.rfl)
    simpa using hE.add hD
  apply hasDensity_of_agree_off hasDensity_odd (hasDensity_zero_image_succ hU)
  intro y hy
  constructor
  · rw [image_s_distinctOddSemiprimes]
    rintro ⟨_, ⟨p, q, _, _, hpo, hqo, _, rfl⟩, rfl⟩
    exact (hpo.add_odd hqo).add_one
  · intro ho
    by_contra hmiss
    exact hy (odd_sdiff_image_s_distinctOddSemiprimes_subset ⟨ho, hmiss⟩)

/-- Almost-all binary Goldbach implies the positive-density image variant of Erdős #955. -/
theorem positive_density_of_goldbachExceptions (hE : goldbachExceptions.HasDensity 0) :
    type_of% @_root_.Erdos955.erdos_955.variants.positive_density :=
  ⟨distinctOddSemiprimes, hasBuckDensityZero_distinctOddSemiprimes.hasDensity_zero,
    1 / 2, by norm_num, hasDensity_image_s_distinctOddSemiprimes hE⟩

end ErdosSwarm.Erdos955
