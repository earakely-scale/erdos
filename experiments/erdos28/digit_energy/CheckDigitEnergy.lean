import ErdosSwarm

/-! The energy transfer written in terms of the block and its ordered representation counts. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

private abbrev B := digitBlock

private noncomputable def C (q : ℕ) (D : Finset ℕ) (h : ℕ) : ℕ :=
  ∑ s ∈ range (2 * q), sumRep (D : Set ℕ) s * sumRep (D : Set ℕ) (s + h)

example (q : ℕ) (D : Finset ℕ) :
    (B q D 0).addEnergy (B q D 0) = 1 ∧
    (∑ n ∈ range (q ^ 0), sumRep (B q D 0 : Set ℕ) n *
      sumRep (B q D 0 : Set ℕ) (q ^ 0 + n)) = 0 := by
  simpa only [digitBlockEnergy, digitBlockOverlap, cnt_eq_sumRep] using
    And.intro (digitBlockEnergy_zero q D) (digitBlockOverlap_zero q D)

example {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    2 * (∑ n ∈ range (q ^ k), sumRep (B q D k : Set ℕ) n *
      sumRep (B q D k : Set ℕ) (q ^ k + n)) ≤
      (B q D k).addEnergy (B q D k) := by
  simpa only [digitBlockEnergy, digitBlockOverlap, cnt_eq_sumRep] using
    two_mul_digitBlockOverlap_le hD k

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (k : ℕ) :
    (B q D (k + 1)).addEnergy (B q D (k + 1)) =
      C q D 0 * (B q D k).addEnergy (B q D k) + 2 * C q D 1 *
        ∑ n ∈ range (q ^ k),
          sumRep (B q D k : Set ℕ) n * sumRep (B q D k : Set ℕ) (q ^ k + n) := by
  simpa only [C, two_mul, digitBlockEnergy, digitBlockOverlap,
    digitSumCorrelation, cnt_eq_sumRep] using
    digitBlockEnergy_succ hq hD k

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (k : ℕ) :
    (∑ n ∈ range (q ^ (k + 1)), sumRep (B q D (k + 1) : Set ℕ) n *
        sumRep (B q D (k + 1) : Set ℕ) (q ^ (k + 1) + n)) =
      C q D q * (B q D k).addEnergy (B q D k) + (C q D (q - 1) + C q D (q + 1)) *
        ∑ n ∈ range (q ^ k),
          sumRep (B q D k : Set ℕ) n * sumRep (B q D k : Set ℕ) (q ^ k + n) := by
  simpa only [C, two_mul, digitBlockEnergy, digitBlockOverlap,
    digitSumCorrelation, cnt_eq_sumRep] using
    digitBlockOverlap_succ hq hD k

-- With no digits, the energy and overlap vanish immediately after the empty word.
example {q : ℕ} (hq : 1 < q) (k : ℕ) :
    digitBlockEnergy q ∅ (k + 1) = 0 ∧ digitBlockOverlap q ∅ (k + 1) = 0 := by
  have hz (h : ℕ) : digitSumCorrelation q ∅ h = 0 := by simp [digitSumCorrelation, cnt]
  rw [digitBlockEnergy_succ hq (empty_subset _), digitBlockOverlap_succ hq (empty_subset _)]
  simp [hz]

private def transferRows (q : ℕ) (D : Finset ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((digitSumCorrelation q D 0, 2 * digitSumCorrelation q D 1),
    (digitSumCorrelation q D q, digitSumCorrelation q D (q - 1) + digitSumCorrelation q D (q + 1)))

example : transferRows 2 {0, 1} = ((6, 8), (1, 4)) := by decide
example : transferRows 3 {0, 2} = ((6, 0), (0, 5)) := by decide
example : transferRows 5 {0, 1, 3} = ((15, 20), (2, 4)) := by decide

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockEnergy_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockEnergy_zero

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockOverlap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockOverlap_zero

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockEnergy_eq_sum_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockEnergy_eq_sum_pair

/-- info: 'ErdosSwarm.Erdos28Windows.two_mul_digitBlockOverlap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_mul_digitBlockOverlap_le

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockEnergy_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockEnergy_succ

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockOverlap_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockOverlap_succ
