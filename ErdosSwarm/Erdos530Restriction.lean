import Mathlib.Combinatorics.Additive.Energy

/-!
# Energy bounds for subsets in Erdős problem 530

The finite estimates in Proposition 6 of `experiments/erdos530/lower-middle-energy/NOTES.md`
bound the size of a subset with small doubling or small additive energy. We use natural
parameters and Mathlib's ordered-quadruple count `Finset.addEnergy`. The note derives the
uniform limits in equation (12) on paper. The general Sidon lower-bound problem remains open.
-/

namespace ErdosSwarm.Erdos530Restriction

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

-- Swapping and negating the last two entries sends a + c = b + d to a - d = b - c.
private theorem addEnergy_neg_right (s t : Finset G) : s.addEnergy (-t) = s.addEnergy t := by
  symm
  unfold Finset.addEnergy
  refine Finset.card_equiv ((Equiv.refl (G × G)).prodCongr
    ((Equiv.prodComm G G).trans ((Equiv.neg G).prodCongr (Equiv.neg G)))) ?_
  rintro ⟨⟨a, b⟩, c, d⟩
  simp [add_neg_eq_add_neg_iff_add_eq_add, and_comm]

/-- Cauchy–Schwarz on ordered differences of `B`, all of which lie in `A - A`. -/
theorem card_pow_four_le_card_sub_mul_energy (hBA : B ⊆ A) :
    B.card ^ 4 ≤ (A - A).card * B.addEnergy B := by
  calc
    B.card ^ 4 ≤ (B - B).card * B.addEnergy B := by
      simpa only [Finset.card_neg, ← pow_add, ← sub_eq_add_neg, addEnergy_neg_right]
        using Finset.le_card_add_mul_addEnergy B (-B)
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.sub_subset_sub hBA hBA))

/-- Every ordered additive quadruple of a subset is also one of the ambient set. -/
theorem energy_le_of_subset (hBA : B ⊆ A) : B.addEnergy B ≤ A.addEnergy A :=
  Finset.addEnergy_mono hBA hBA

/-- Cauchy–Schwarz applied to the ordered pair-sum multiplicities of a finite set. -/
theorem card_pow_four_le_card_add_mul_energy (B : Finset G) :
    B.card ^ 4 ≤ (B + B).card * B.addEnergy B := by
  simpa only [← pow_add] using Finset.le_card_add_mul_addEnergy B B

/-- A subset with doubling at most `K` has cubed size at most `K` times the ambient energy. -/
theorem card_cube_le_of_small_doubling (hBA : B ⊆ A) {K : ℕ}
    (hK : (B + B).card ≤ K * B.card) : B.card ^ 3 ≤ K * A.addEnergy A := by
  obtain hB | hB := B.eq_empty_or_nonempty
  · simp [hB]
  apply Nat.le_of_mul_le_mul_right _ hB.card_pos
  calc
    B.card ^ 3 * B.card = B.card ^ 4 := (pow_succ _ 3).symm
    _ ≤ (B + B).card * B.addEnergy B := card_pow_four_le_card_add_mul_energy B
    _ ≤ (K * B.card) * A.addEnergy A := Nat.mul_le_mul hK (energy_le_of_subset hBA)
    _ = (K * A.addEnergy A) * B.card := by ac_rfl

/-- A bound on the subset's energy gives a size bound in terms of the ambient difference set. -/
theorem card_cube_le_of_small_energy (hBA : B ⊆ A) {C : ℕ}
    (hC : (B.addEnergy B) ^ 2 ≤ C ^ 2 * B.card ^ 5) :
    B.card ^ 3 ≤ C ^ 2 * (A - A).card ^ 2 := by
  obtain hB | hB := B.eq_empty_or_nonempty
  · simp [hB]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hB.card_pos 5)
  calc
    B.card ^ 3 * B.card ^ 5 = (B.card ^ 4) ^ 2 := by rw [← pow_add, ← pow_mul]
    _ ≤ ((A - A).card * B.addEnergy B) ^ 2 :=
      Nat.pow_le_pow_left (card_pow_four_le_card_sub_mul_energy hBA) 2
    _ = (A - A).card ^ 2 * (B.addEnergy B) ^ 2 := mul_pow _ _ _
    _ ≤ (A - A).card ^ 2 * (C ^ 2 * B.card ^ 5) := Nat.mul_le_mul_left _ hC
    _ = (C ^ 2 * (A - A).card ^ 2) * B.card ^ 5 := by ac_rfl

end ErdosSwarm.Erdos530Restriction
