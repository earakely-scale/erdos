import ErdosSwarm

/-! Interval thickening, the low-digit carry, and the two exponent estimates for Erdős #28. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example (D : Finset ℕ) (L : ℕ) (hL : 0 < L) :
    (thickenDigits L D).card = L * D.card := card_thickenDigits hL D

example (D : Finset ℕ) (t u L : ℕ) (hu : u < L) :
    sumRep (thickenDigits L D : Set ℕ) (L * t + u) =
      (u + 1) * sumRep (D : Set ℕ) t +
        (if t = 0 then 0 else (L - 1 - u) * sumRep (D : Set ℕ) (t - 1)) :=
  sumRep_thickenDigits D t hu

example (D : Finset ℕ) : thickenDigits 1 D = D := by
  ext a
  simp [thickenDigits, range_one]

example (D : Finset ℕ) (t : ℕ) :
    sumRep (thickenDigits 1 D : Set ℕ) t = sumRep (D : Set ℕ) t := by
  simpa using sumRep_thickenDigits D t (by decide : 0 < 1)

example (D : Finset ℕ) {u L : ℕ} (hu : u < L) :
    sumRep (thickenDigits L D : Set ℕ) u = (u + 1) * sumRep (D : Set ℕ) 0 := by
  simpa using sumRep_thickenDigits D 0 hu

example : thickenDigits 3 {0, 2} = {0, 1, 2, 6, 7, 8} := by decide

example : sumRep (thickenDigits 3 {0, 2} : Set ℕ) 6 = 2 ∧
    sumRep (thickenDigits 3 {0, 2} : Set ℕ) 8 = 6 ∧
    sumRep (thickenDigits 3 {0, 2} : Set ℕ) 10 = 2 := by
  simp only [← cnt_eq_sumRep]
  decide

-- At target 6 the count is 1 from low sum 0 and 4 from low sum 3.
example : sumRep (thickenDigits 3 {0, 1, 3} : Set ℕ) 6 = 5 := by
  rw [← cnt_eq_sumRep]
  decide

example {L q : ℕ} {D : Finset ℕ} (hL : 0 < L) (hD : D ⊆ range q)
    (hc : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    thickenDigits L D ⊆ range (L * q) ∧
      (∀ r < L * q, ∃ a ∈ thickenDigits L D, ∃ b ∈ thickenDigits L D, a + b = r) ∧
      ∀ r, L ≤ r → r < L * q → L ≤ sumRep (thickenDigits L D : Set ℕ) r :=
  ⟨thickenDigits_subset hD, thickenDigits_cover hL hc, fun _ => le_sumRep_thickenDigits hc⟩

example {L q : ℕ} {D : Finset ℕ} (hL : 0 < L) (hq : 1 < q) (hD : D ⊆ range q)
    (hc : ∀ t < q, ∃ a ∈ D, ∃ b ∈ D, a + b = t) :
    (1 - 1 / (q : ℝ)) * Real.log L ≤
        digitLogExponent (L * q) (thickenDigits L D) * Real.log (L * q : ℕ) ∧
      digitLogExponent (L * q) (thickenDigits L D) * Real.log (L * q : ℕ) ≤
        2 * Real.log D.card - Real.log q + Real.log L :=
  thickenDigits_exponent_bounds hL hq hD hc

example {L m : ℕ} (hL : 0 < L) (hm : 1 < m) :
    (1 - 1 / (m : ℝ) ^ 2) * Real.log L ≤
        digitLogExponent (L * m ^ 2) (thickenDigits L (crossDigits m)) * Real.log (L * m ^ 2 : ℕ) ∧
      digitLogExponent (L * m ^ 2) (thickenDigits L (crossDigits m)) * Real.log (L * m ^ 2 : ℕ) <
        Real.log (4 * (L : ℝ)) :=
  thickenCrossDigits_exponent_bounds hL hm

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_place_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_place_eq

/-- info: 'ErdosSwarm.Erdos28Windows.card_thickenDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_thickenDigits

/-- info: 'ErdosSwarm.Erdos28Windows.thickenDigits_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thickenDigits_subset

/-- info: 'ErdosSwarm.Erdos28Windows.thickenDigits_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thickenDigits_cover

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_thickenDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_thickenDigits

/-- info: 'ErdosSwarm.Erdos28Windows.le_sumRep_thickenDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_sumRep_thickenDigits

/-- info: 'ErdosSwarm.Erdos28Windows.thickenDigits_exponent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thickenDigits_exponent_bounds

/-- info: 'ErdosSwarm.Erdos28Windows.thickenCrossDigits_exponent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thickenCrossDigits_exponent_bounds
