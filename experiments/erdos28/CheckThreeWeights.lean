import ErdosSwarm

/-! The three triangular weights, including zero width. -/

open ErdosSwarm.Erdos28 ErdosSwarm.Erdos530Gap Finset

example (m d D : ℕ) :
    (3*m-d)*D ≤ (3*m-d) + (2*m-d) + (m-d) + m * D.choose 2 :=
  three_weight_le m d D

example (H d : ℕ) :
    (differenceStarts (range H) d).card = H-d :=
  card_interval_difference_starts H d

example {A : Set ℕ} {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) (m : ℕ) :
    4 * (∑ d ∈ Ico 1 N, (3*m-d) * (differenceStarts S d).card) ≤
      28*m^2 + m * (representationExcessMass A (2*N) + S.card) :=
  three_weight_difference_le hS hA m

example {A : Set ℕ} {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) :
    4 * (∑ d ∈ Ico 1 N, (3*0-d) * (differenceStarts S d).card) ≤ 0 := by
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,mul_zero,add_zero] using
    three_weight_difference_le hS hA 0

#print axioms three_weight_le
#print axioms card_interval_difference_starts
#print axioms three_weight_difference_le
