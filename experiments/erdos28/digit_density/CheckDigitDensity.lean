import ErdosSwarm

/-!
# Checks for the density-one theorem of covering digit families

Under ordinary single-digit coverage, `A = ⋃ k, digitBlock q D k` is an additive basis.
For every fixed cap `B`, more than `B` ordered representations occur on a set of density
one. The checks below restate the general theorems, specialize them to the radix-`19` and
radix-`71` witnesses, and treat `q = 2`, `D = {0, 1}`, `B = 0` explicitly.
-/

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows
open scoped Pointwise

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) :
    (⋃ k, (digitBlock q D k : Set ℕ)) + (⋃ k, (digitBlock q D k : Set ℕ)) = Set.univ :=
  digitFamily_add_self hq hcover

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (B : ℕ) :
    {n | B < sumRep (⋃ k, (digitBlock q D k : Set ℕ)) n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily hq hD hcover B

-- The digit-count lower bound used in the proof.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (n : ℕ) :
    2 ^ (Nat.digits q n).count 1 ≤ sumRep (⋃ k, (digitBlock q D k : Set ℕ)) n :=
  two_pow_onesCount_le_sumRep hq hD hcover n

-- The finite exceptional-count estimate at the radix powers.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (B k : ℕ) :
    (({n | sumRep (⋃ k, (digitBlock q D k : Set ℕ)) n ≤ B} ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤
      2 ^ B * ((q : ℝ) - 1 / 2) ^ k :=
  ncard_sumRep_digitFamily_le_le hq hD hcover B k

example {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    ∑ n ∈ range (q ^ k), ((1 : ℝ) / 2) ^ (Nat.digits q n).count 1 = ((q : ℝ) - 1 / 2) ^ k :=
  sum_half_pow_onesCount hq k

-- The radix-19 and radix-71 witnesses, with the accepted coverage.
example (B : ℕ) : {n | B < sumRep (⋃ k, (digitBlock 19 digits19 k : Set ℕ)) n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily (by decide) digits19_subset digits19_cover B

example (B : ℕ) : {n | B < sumRep (⋃ k, (digitBlock 71 digits71 k : Set ℕ)) n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily (by decide) digits71_subset digits71_cover B

example : digitFamily 19 digits19 + digitFamily 19 digits19 = Set.univ ∧
    digitFamily 71 digits71 + digitFamily 71 digits71 = Set.univ :=
  ⟨digitFamily_add_self (by decide) digits19_cover,
    digitFamily_add_self (by decide) digits71_cover⟩

-- Binary digits `{0, 1}`, cap `B = 0`.
theorem binary_cover : ∀ r < 2, ∃ d ∈ ({0, 1} : Finset ℕ), ∃ e ∈ ({0, 1} : Finset ℕ),
    d + e = r := by
  decide

example : digitFamily 2 {0, 1} + digitFamily 2 {0, 1} = Set.univ :=
  digitFamily_add_self one_lt_two binary_cover

example : {n | 0 < sumRep (⋃ k, (digitBlock 2 {0, 1} k : Set ℕ)) n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily one_lt_two (by decide) binary_cover 0

-- Digit `1` has the two ordinary representations `0 + 1` and `1 + 0`.
example : 2 ≤ sumRep (({0, 1} : Finset ℕ) : Set ℕ) 1 := two_le_sumRep_digit_one one_lt_two binary_cover

-- `5 = 101₂` has two ones, so it has at least `4` ordered representations.
example : onesCount 2 5 = 2 ∧ 4 ≤ sumRep (digitFamily 2 {0, 1}) 5 :=
  ⟨by decide, by simpa [show onesCount 2 5 = 2 by decide] using
    two_pow_onesCount_le_sumRep one_lt_two (by decide) binary_cover 5⟩

/-- info: 'ErdosSwarm.Erdos28Windows.digitFamily_add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digitFamily_add_self

/--
info: 'ErdosSwarm.Erdos28Windows.hasDensity_one_lt_sumRep_digitFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDensity_one_lt_sumRep_digitFamily

/-- info: 'ErdosSwarm.Erdos28Windows.two_pow_onesCount_le_sumRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_pow_onesCount_le_sumRep

/-- info: 'ErdosSwarm.Erdos28Windows.ncard_sumRep_digitFamily_le_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ncard_sumRep_digitFamily_le_le
