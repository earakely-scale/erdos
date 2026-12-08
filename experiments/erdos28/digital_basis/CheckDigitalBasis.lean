import ErdosSwarm

/-! Root-import checks for the base-four additive basis in Erdős problem 28. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28
open scoped Pointwise

example : digitalBasis = radixCantor ∪ (fun x : ℕ => 2 * x) '' radixCantor := rfl

example : digitalBasis + digitalBasis = Set.univ := digitalBasis_add_self

example : {n | sumRep digitalBasis n ≠ 2}.upperDensity = 0 :=
  upperDensity_digitalBasis_exceptions

example : {n | sumRep digitalBasis n = 2}.HasDensity 1 :=
  hasDensity_one_sumRep_digitalBasis_eq_two

example : ∀ M : ℕ, ∃ n, M < sumRep digitalBasis n := sumRep_digitalBasis_unbounded

example (k : ℕ) :
    prefixCount {n | sumRep digitalBasis n ≠ 2} (4 ^ k) ≤ 2 * 3 ^ k :=
  prefixCount_digitalBasis_exceptions_pow_four_le k

example (k : ℕ) :
    let B := (fun x : ℕ => 2 * x) '' radixCantor
    prefixCount ((radixCantor + radixCantor) ∪ (B + B)) (4 ^ k) ≤ 2 * 3 ^ k :=
  prefixCount_digitalBasis_unmixed_pow_four_le k

-- The sole integer below 4^0 has one diagonal representation.
example : prefixCount {n | sumRep digitalBasis n ≠ 2} (4 ^ 0) = 1 := by
  classical
  have h0 : 0 ∈ digitalBasis := Or.inl (by simp [radixCantor, baseFourDigitsLT])
  have hrep : sumRep digitalBasis 0 = 1 := by simp [sumRep_def, Finset.filter_singleton, h0]
  have hI : Set.Iio (1 : ℕ) = {0} := by
    ext n
    simp only [Set.mem_Iio, Set.mem_singleton_iff]
    omega
  have he : 0 ∈ {n | sumRep digitalBasis n ≠ 2} := by
    change sumRep digitalBasis 0 ≠ 2
    omega
  rw [pow_zero, prefixCount, hI, Set.inter_singleton_of_mem he, Set.ncard_singleton]

-- The two ordered representations of 3 are (1,2) and (2,1).
example : sumRep digitalBasis 3 = 2 ∧
    ∀ p ∈ ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)),
      p.1 ∈ digitalBasis ∧ p.2 ∈ digitalBasis ∧ p.1 + p.2 = 3 := by
  have h1 : 1 ∈ radixCantor := by simp [radixCantor, baseFourDigitsLT]
  constructor
  · apply sumRep_digitalBasis_eq_two
    rintro (hc | hb)
    · rw [radixCantor_add_self] at hc
      simp [baseFourDigitsLT] at hc
    · obtain ⟨_, ⟨a, _, rfl⟩, _, ⟨b, _, rfl⟩, hab⟩ := Set.mem_add.mp hb
      change 2 * a + 2 * b = 3 at hab
      omega
  · have h1A : 1 ∈ digitalBasis := Or.inl h1
    have h2A : 2 ∈ digitalBasis := Or.inr ⟨1, h1, rfl⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨h1A, h2A, rfl⟩
    · exact ⟨h2A, h1A, rfl⟩

#print axioms digitalBasis_add_self
#print axioms sumRep_digitalBasis_eq_two
#print axioms prefixCount_digitalBasis_unmixed_pow_four_le
#print axioms prefixCount_digitalBasis_exceptions_pow_four_le
#print axioms upperDensity_digitalBasis_exceptions
#print axioms hasDensity_one_sumRep_digitalBasis_eq_two
#print axioms sumRep_digitalBasis_unbounded
