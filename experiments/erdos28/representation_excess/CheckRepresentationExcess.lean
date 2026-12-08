import ErdosSwarm

/-! # Repeated differences and weighted excess for finite prefixes -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset
open ErdosSwarm.Erdos530Gap (differenceStarts)

example (A : Set ℕ) (X : ℕ) : representationExcessMass A X =
    ∑ s ∈ range X, sumRep A s * (sumRep A s - 2) := rfl

example (A : Set ℕ) {X Y : ℕ} (h : X ≤ Y) :
    representationExcessMass A X ≤ representationExcessMass A Y :=
  representationExcessMass_mono A h

example {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    4 * (∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2) +
        2 * (∑ s ∈ range (2 * N), sumRep (S : Set ℕ) s) =
      (∑ s ∈ range (2 * N), sumRep (S : Set ℕ) s ^ 2) + S.card :=
  four_mul_sum_choose_differenceStarts_add_two_mul_sumRep hS

example (A : Set ℕ) (N : ℕ) :
    2 * (prefixCount A N) ^ 2 ≤
      4 * (N - 1) + 3 * prefixCount A N + representationExcessMass A (2 * N) :=
  two_mul_prefixCount_sq_le_representationExcessMass A N

example (A : Set ℕ) : representationExcessMass A 0 = 0 ∧
    2 * (prefixCount A 0) ^ 2 ≤ representationExcessMass A 0 := by
  simp [representationExcessMass]

-- The single diagonal pair contributes one to both moments and zero to excess.
private def single : Finset ℕ := {2}

example : (∑ d ∈ Ico 1 3, (differenceStarts single d).card.choose 2) = 0 ∧
    (∑ s ∈ range 6, sumRep (single : Set ℕ) s) = 1 ∧
    (∑ s ∈ range 6, sumRep (single : Set ℕ) s ^ 2) = 1 ∧
    representationExcessMass (single : Set ℕ) 6 = 0 := by
  unfold representationExcessMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

private def four : Finset ℕ := {0, 1, 2, 3}

-- The three excess contributions at 2, 3 and 4 are 3, 8 and 3.
example : sumRep (four : Set ℕ) 2 = 3 ∧ sumRep (four : Set ℕ) 3 = 4 ∧
    representationExcessMass (four : Set ℕ) 8 = 14 ∧
    (∑ d ∈ Ico 1 4, (differenceStarts four d).card.choose 2) = 4 ∧
    (∑ s ∈ range 8, sumRep (four : Set ℕ) s ^ 2) = 44 := by
  unfold representationExcessMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

#print axioms representationExcessMass_mono
#print axioms four_mul_sum_choose_differenceStarts_add_two_mul_sumRep
#print axioms two_mul_prefixCount_sq_le_representationExcessMass
