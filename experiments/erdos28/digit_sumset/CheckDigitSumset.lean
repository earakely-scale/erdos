import ErdosSwarm

/-! Check the support, prefix count and density of digit-family sumsets in radices 5 and 3. -/

open Finset ErdosSwarm.Erdos28Windows
open scoped Pointwise

example {q : ℕ} {D : Finset ℕ} (h0 : 0 ∈ D) :
    digitFamily q D + digitFamily q D = digitFamily q (D + D) :=
  digitFamily_add_self_eq_digitFamily q h0

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (k : ℕ) :
    ((digitFamily q D + digitFamily q D) ∩ Set.Iio (q ^ k)).ncard = (D + D).card ^ k :=
  ncard_digitFamily_add_self_inter_Iio_pow hq h0 hnc k

example {q r : ℕ} {D : Finset ℕ} (hq : 1 < q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hr : r < q) (hmiss : r ∉ D + D) :
    (digitFamily q D + digitFamily q D).HasDensity 0 :=
  hasDensity_zero_digitFamily_add_self_of_missing_digit hq h0 hnc hr hmiss

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hcover : range q ⊆ D + D) :
    digitFamily q D + digitFamily q D = Set.univ :=
  digitFamily_add_self_eq_univ_of_range_subset hq hcover

private theorem sums_zero_one : ({0, 1} : Finset ℕ) + {0, 1} = range 3 := by decide

-- In radix five the allowed sum digits are 0, 1 and 2.
example : digitBlock 5 {0, 1} 2 + digitBlock 5 {0, 1} 2 =
    {0, 1, 2, 5, 6, 7, 10, 11, 12} := by decide

example (k : ℕ) :
    ((digitFamily 5 {0, 1} + digitFamily 5 {0, 1}) ∩ Set.Iio (5 ^ k)).ncard = 3 ^ k := by
  rw [ncard_digitFamily_add_self_inter_Iio_pow (q := 5) (D := {0, 1})
    (by decide) (by decide) (by decide), sums_zero_one, card_range]

example : (digitFamily 5 {0, 1} + digitFamily 5 {0, 1}).HasDensity 0 :=
  hasDensity_zero_digitFamily_add_self_of_missing_digit (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- The same three sum digits exhaust the ternary alphabet.
example : digitFamily 3 {0, 1} + digitFamily 3 {0, 1} = Set.univ :=
  digitFamily_add_self_eq_univ_of_range_subset (by decide) sums_zero_one.ge

/-- info: 'ErdosSwarm.Erdos28Windows.digitFamily_add_self_eq_digitFamily' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitFamily_add_self_eq_digitFamily

/-- info: 'ErdosSwarm.Erdos28Windows.ncard_digitFamily_add_self_inter_Iio_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ncard_digitFamily_add_self_inter_Iio_pow

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_digitFamily_add_self_of_missing_digit' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_digitFamily_add_self_of_missing_digit

/-- info: 'ErdosSwarm.Erdos28Windows.digitFamily_add_self_eq_univ_of_range_subset' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitFamily_add_self_eq_univ_of_range_subset
