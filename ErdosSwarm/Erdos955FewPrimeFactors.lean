import ErdosSwarm.Erdos955BuckDensity

/-!
# Aliquot values with few distinct prime factors

Choose a prime modulus with more unit classes than the allowed number of prime
factors. The prime-square sieve supplies a factor of exponent one in each
class outside a set of upper Buck density zero. The same bound on the
exceptional set holds after any fixed number of aliquot steps.
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)

/-- Integers with at most `K` distinct prime factors have upper Buck density zero. -/
theorem hasBuckDensityZero_card_primeFactors_le (K : ℕ) :
    HasBuckDensityZero {n : ℕ | n.primeFactors.card ≤ K} := by
  classical
  obtain ⟨m, hm, hprime⟩ := Nat.exists_infinite_primes (K + 2)
  let _ : NeZero m := ⟨hprime.ne_zero⟩
  let E (a : (ZMod m)ˣ) : Set ℕ :=
    {n | ∀ p : ℕ, p.Prime ∧ (p : ZMod m) = a → p ∣ n → p ^ 2 ∣ n}
  apply (hasBuckDensityZero_biUnion_finset univ E (fun a _ =>
    hasBuckDensityZero_no_prime_divides_once_in_residueClass hprime.pos a.isUnit)).mono
  intro n hn
  let U : Finset (ZMod m) := univ.map ⟨Units.val, Units.val_injective⟩
  have hcard : U.card = m - 1 := by
    simp [U, ZMod.card_units_eq_totient, Nat.totient_prime hprime]
  have hlt : (n.primeFactors.image (fun p : ℕ => (p : ZMod m))).card < U.card := by
    apply lt_of_le_of_lt card_image_le
    change n.primeFactors.card ≤ K at hn
    omega
  obtain ⟨a, ha, hmiss⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨u, _, rfl⟩ := mem_map.mp ha
  refine Set.mem_iUnion₂.mpr ⟨u, mem_univ _, ?_⟩
  intro p hp hpn
  by_cases hn0 : n = 0
  · simp [hn0]
  · exact (hmiss (mem_image.mpr ⟨p, hp.1.mem_primeFactors hpn hn0, hp.2⟩)).elim

/-- For each fixed time the inputs yielding at most `K` distinct prime factors
under aliquot iteration have upper Buck density zero. -/
theorem hasBuckDensityZero_card_primeFactors_iterate_s_le (K j : ℕ) :
    HasBuckDensityZero {n : ℕ | (s^[j] n).primeFactors.card ≤ K} :=
  (hasBuckDensityZero_card_primeFactors_le K).preimage_iterate_s j

/-- Products of two distinct odd primes, the proposed input set for the
positive-density image variant of Erdős #955. -/
def distinctOddSemiprimes : Set ℕ :=
  {n | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ n = p * q}

/-- A product of two primes has at most two distinct prime divisors. -/
theorem card_primeFactors_mul_primes_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors.card ≤ 2 := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  simpa only [card_singleton] using card_union_le ({p} : Finset ℕ) {q}

/-- The distinct odd semiprimes have upper Buck density zero. -/
theorem hasBuckDensityZero_distinctOddSemiprimes : HasBuckDensityZero distinctOddSemiprimes := by
  apply (hasBuckDensityZero_card_primeFactors_le 2).mono
  rintro n ⟨p, q, hp, hq, _, _, _, rfl⟩
  exact card_primeFactors_mul_primes_le_two hp hq

/-- Inputs reaching a distinct odd semiprime at a fixed time have upper Buck density zero. -/
theorem hasBuckDensityZero_preimage_iterate_s_distinctOddSemiprimes (j : ℕ) :
    HasBuckDensityZero (s^[j] ⁻¹' distinctOddSemiprimes) :=
  hasBuckDensityZero_distinctOddSemiprimes.preimage_iterate_s j

end ErdosSwarm.Erdos955
