import Mathlib

/-!
# Counting units in a cyclic set by a divisor sieve

For Erdős #30, a unit of the exponent set of a Singer line corresponds to a
projective generator on that line. We assume a discrepancy bound on the number
of exponents divisible by each divisor of the modulus. The conclusion applies
even when several small primes divide the modulus.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {m : ℕ} (S : Finset (ZMod m))

private def sift (d : ℕ) (P : Finset ℕ) : Finset (ZMod m) :=
  S.filter fun x => d ∣ x.val ∧ ∀ p ∈ P, ¬ p ∣ x.val

private theorem sift_step {d p : ℕ} (P : Finset ℕ) (h : d.Coprime p) :
    (sift S d (insert p P)).card + (sift S (d*p) P).card = (sift S d P).card := by
  have ha : sift S d (insert p P) = (sift S d P).filter fun x => ¬ p ∣ x.val := by
    ext x
    simp only [sift, mem_filter, forall_mem_insert]
    tauto
  have hb : sift S (d*p) P = (sift S d P).filter fun x => p ∣ x.val := by
    ext x
    have he : d*p ∣ x.val ↔ d ∣ x.val ∧ p ∣ x.val :=
      ⟨fun hx => ⟨dvd_of_mul_right_dvd hx, dvd_of_mul_left_dvd hx⟩,
        fun hx => h.mul_dvd_of_dvd_of_dvd hx.1 hx.2⟩
    simp only [sift, mem_filter, he]
    tauto
  rw [ha, hb, add_comm, card_filter_add_card_filter_not]

private theorem sift_bound {B : ℝ}
    (hB : ∀ d : ℕ, d ∣ m → |((S.filter fun x => d ∣ x.val).card : ℝ) - S.card / (d : ℝ)| ≤ B)
    {P : Finset ℕ} (hP : P ⊆ m.primeFactors) {d : ℕ} (hd : d ∣ m)
    (hc : ∀ p ∈ P, d.Coprime p) :
    |((sift S d P).card : ℝ) - S.card / (d : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤
      2 ^ P.card * B := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa [sift] using hB d hd
  | @insert p P hp ih =>
    have hp' := hP (mem_insert_self p P)
    have hs : P ⊆ m.primeFactors := (subset_insert p P).trans hP
    rw [forall_mem_insert] at hc
    have h₁ := ih hs hd hc.2
    have h₂ := ih hs (hc.1.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hp'))
      (fun r hr => (hc.2 r hr).mul_left ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hp') (Nat.prime_of_mem_primeFactors (hs hr))).mpr
          (fun he => hp (he.symm ▸ hr))))
    have he : ((sift S d (insert p P)).card : ℝ) + (sift S (d*p) P).card =
        (sift S d P).card := by exact_mod_cast sift_step S P hc.1
    rw [prod_insert hp, card_insert_of_notMem hp, pow_succ, eq_sub_of_add_eq he]
    rw [Nat.cast_mul] at h₂
    simp only [div_eq_mul_inv, mul_inv_rev] at h₁ h₂ ⊢
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

/-- Divisor discrepancy at most B implies unit-count error at most B times
the number of squarefree divisors of the modulus. -/
theorem abs_card_units_sub_le [NeZero m] {B : ℝ}
    (hB : ∀ d : ℕ, d ∣ m → |((S.filter fun x => d ∣ x.val).card : ℝ) - S.card / (d : ℝ)| ≤ B) :
    |((S.filter IsUnit).card : ℝ) - S.card * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))| ≤
      2 ^ m.primeFactors.card * B := by
  have he : sift S 1 m.primeFactors = S.filter IsUnit := by
    ext x
    simp only [sift, mem_filter, one_dvd, true_and]
    refine and_congr_right fun _ => ?_
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    constructor
    · exact fun h => Nat.coprime_of_dvd fun p hp hx hm =>
        h p (Nat.mem_primeFactors.mpr ⟨hp, hm, NeZero.ne m⟩) hx
    · intro h p hp hx
      exact (Nat.prime_of_mem_primeFactors hp).ne_one
        (Nat.eq_one_of_dvd_coprimes h hx (Nat.dvd_of_mem_primeFactors hp))
  simpa only [he, Nat.cast_one, div_one] using
    sift_bound S hB (Subset.refl m.primeFactors) (one_dvd m) (fun _ _ => Nat.coprime_one_left _)

end ErdosSwarm.Erdos30
