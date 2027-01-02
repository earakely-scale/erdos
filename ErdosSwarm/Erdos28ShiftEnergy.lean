import ErdosSwarm.Erdos28FourfoldMass

/-!
# The second moment after adding a short interval

Count the shifted pairs reaching each position. Two different pairs
at the same position determine equal positive differences in the
prefix and the shifting interval. Charge repeated differences in the
prefix to the fourfold sums by the accepted collision estimate.
-/

namespace ErdosSwarm.Erdos28

open Finset Erdos530Gap

/-- The shifted pairs summing to i. -/
def shiftedPairs (S : Finset ℕ) (H i : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ range H).filter fun p => p.1 + p.2 = i

private def starts (S : Finset ℕ) (H i : ℕ) :=
  S.filter fun a => a ≤ i ∧ i < a+H

private theorem shifted_card (S : Finset ℕ) (H i : ℕ) :
    (shiftedPairs S H i).card = (starts S H i).card := by
  apply card_nbij' Prod.fst (fun a => (a,i-a))
  · rintro ⟨a,b⟩ h
    simp only [mem_coe,shiftedPairs,starts,mem_filter,mem_product,mem_range] at h ⊢
    exact ⟨h.1.1,by omega,by omega⟩
  · intro a h
    simp only [mem_coe,shiftedPairs,starts,mem_filter,mem_product,mem_range] at h ⊢
    exact ⟨⟨h.1,by omega⟩,by omega⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_coe,shiftedPairs,mem_filter,Prod.mk.injEq] at h ⊢
    exact ⟨trivial,by omega⟩
  · exact fun _ _ => rfl

private theorem shifted_choose {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) (H m : ℕ) :
    ∑ i ∈ range m, (shiftedPairs S H i).card.choose 2 ≤
      H.choose 2 + H * ∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2 := by
  let B i := starts S H i
  let C i := ((B i) ×ˢ (B i)).filter fun p => p.1 < p.2
  let D := Ico 1 (min N H)
  have h₁ : ∑ i ∈ range m, (shiftedPairs S H i).card.choose 2 ≤
      ∑ d ∈ D, (differenceStarts S d).card * (differenceStarts (range H) d).card := by
    have eq (i : ℕ) : (shiftedPairs S H i).card.choose 2 = (C i).card := by
      rw [shifted_card]
      exact card_product_filter_lt.symm
    simp_rw [eq, ← card_product]
    rw [← card_sigma,← card_sigma]
    let f : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
      fun p => ⟨p.2.2-p.2.1,p.2.1,p.1-p.2.2⟩
    apply card_le_card_of_injOn f
    · rintro ⟨i,a,b⟩ h
      simp only [mem_coe,mem_sigma,C,B,starts,mem_filter,mem_product] at h
      have hb := mem_range.mp (hS h.2.1.2.1)
      simp only [f,D,mem_coe,mem_sigma,mem_product,differenceStarts,mem_filter,
        mem_range,mem_Ico,lt_min_iff]
      refine ⟨⟨by omega,by omega,by omega⟩,⟨h.2.1.1.1,?_⟩,by omega,by omega⟩
      rw [show a+(b-a) = b by omega]
      exact h.2.1.2.1
    · rintro ⟨i,a,b⟩ h ⟨j,c,d⟩ h' e
      simp only [mem_coe,mem_sigma,C,B,starts,mem_filter,mem_product] at h h'
      have p := congrArg Sigma.fst e
      have q := congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) e
      simp only [f, Prod.mk.injEq] at p q
      obtain rfl : a = c := q.1
      obtain rfl : b = d := by omega
      obtain rfl : i = j := by omega
      rfl
  have h₂ : ∑ d ∈ D, (differenceStarts (range H) d).card ≤ H.choose 2 := by
    have e := sum_card_differenceStarts_eq_choose (Subset.refl (range H))
    rw [card_range] at e
    exact (sum_le_sum_of_subset (Ico_subset_Ico_right (min_le_right N H))).trans_eq e
  have h₃ : D ⊆ Ico 1 N := Ico_subset_Ico_right (min_le_left N H)
  refine h₁.trans ?_
  calc
    _ ≤ ∑ d ∈ D, ((differenceStarts (range H) d).card +
        H * (differenceStarts S d).card.choose 2) := by
      apply sum_le_sum
      intro d _
      have h : (differenceStarts (range H) d).card ≤ H :=
        (card_filter_le _ _).trans_eq (card_range _)
      have hc (n : ℕ) : n ≤ 1+n.choose 2 := by
        cases n with
        | zero => decide
        | succ n => simp [Nat.choose_succ_succ, Nat.add_left_comm]
      nlinarith only [Nat.mul_le_mul_right (differenceStarts (range H) d).card
        (hc (differenceStarts S d).card), Nat.mul_le_mul_right ((differenceStarts S d).card.choose 2) h]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact Nat.add_le_add h₂ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset h₃))

/-- A window estimate with a penalty for sums with four or more representations. -/
theorem shifted_energy_le (A : Set ℕ) {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) (H m : ℕ) :
    2 * ∑ i ∈ range m, (shiftedPairs S H i).card ^ 2 ≤
      2*H^2 + H*(6*S.card + fourfoldSquareMass A (2*N)) := by
  have mass : ∑ i ∈ range m, (shiftedPairs S H i).card ≤ S.card * H := by
    unfold shiftedPairs
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans_eq (by rw [card_product,card_range])
  simp_rw [← twice_choose_two_add (shiftedPairs S H _).card]
  rw [sum_add_distrib,← mul_sum]
  nlinarith only [mass, shifted_choose hS H m, twice_choose_two_add H,
    Nat.mul_le_mul_left H (four_mul_sum_choose_differenceStarts_le A hS hA),Nat.zero_le H]

end ErdosSwarm.Erdos28
