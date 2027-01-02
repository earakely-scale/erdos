import ErdosSwarm.Erdos530Marginal.Defs

/-!
# Comparing uniform samples of different sizes for Erdős #530

For the passage to fixed sample size in `upper-flat-components/NOTES.md` §5,
count nested pairs of samples. Each member of either layer has the same number
of partners, including when one layer consists of just the empty or full set.
-/

namespace ErdosSwarm.Erdos530Marginal
open Finset

/-- Mean over a uniformly chosen size-`n` subset of `U`. -/
noncomputable def sliceMean (U : Finset ℕ) (n : ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard n, f S) / (U.card.choose n : ℝ)

variable {U : Finset ℕ} {n k : ℕ} {f g : Finset ℕ → ℝ}

private theorem count_extensions {S : Finset ℕ} (hS : S ∈ U.powersetCard n) (hn : n ≤ k) :
    ((U.powersetCard k).filter (S ⊆ ·)).card = (U.card - n).choose (k - n) := by
  obtain ⟨hs, he⟩ := mem_powersetCard.mp hS
  rw [filter_powersetCard_subset S U k hs (he.trans_le hn), card_image_of_injOn,
    card_powersetCard, card_sdiff_of_subset hs, he]
  intro A hA B hB hab
  have aux (C : Finset ℕ) (hC : C ∈ (U \ S).powersetCard (k - S.card)) :
      (C ∪ S) \ S = C := by
    have h := (mem_powersetCard.mp hC).1
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun p => p.1.resolve_right p.2, fun hx => ⟨Or.inl hx, (mem_sdiff.mp (h hx)).2⟩⟩
  exact (aux A hA).symm.trans ((congrArg (fun X => X \ S) hab).trans (aux B hB))

/-- Pointwise comparison on nested pairs implies comparison of the two uniform means. -/
theorem sliceMean_le_of_nested (hn : n ≤ k) (hk : k ≤ U.card)
    (h : ∀ S ⊆ U, ∀ T ⊆ U, S.card = n → T.card = k → S ⊆ T → f S ≤ g T) :
    sliceMean U n f ≤ sliceMean U k g := by
  have hd : ((U.card - n).choose (k - n) : ℝ) * (∑ S ∈ U.powersetCard n, f S) ≤
      (k.choose n : ℝ) * (∑ T ∈ U.powersetCard k, g T) := by
    rw [mul_sum, mul_sum]
    calc
      _ = ∑ S ∈ U.powersetCard n, ∑ T ∈ U.powersetCard k, if S ⊆ T then f S else 0 := by
        refine sum_congr rfl fun S hS => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, count_extensions hS hn]
      _ ≤ ∑ S ∈ U.powersetCard n, ∑ T ∈ U.powersetCard k, if S ⊆ T then g T else 0 := by
        refine sum_le_sum fun S hS => sum_le_sum fun T hT => ?_
        obtain ⟨hs, es⟩ := mem_powersetCard.mp hS
        obtain ⟨ht, et⟩ := mem_powersetCard.mp hT
        split
        · exact h S hs T ht es et ‹_›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun T hT => ?_
        obtain ⟨ht, et⟩ := mem_powersetCard.mp hT
        have he : (U.powersetCard n).filter (· ⊆ T) = T.powersetCard n := by
          ext S
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun p => ⟨p.2, p.1.2⟩, fun p => ⟨⟨p.1.trans ht, p.2⟩, p.1⟩⟩
        rw [← sum_filter, he, sum_const, nsmul_eq_mul, card_powersetCard, et]
  have hp : (0 : ℝ) < U.card.choose n := by exact_mod_cast Nat.choose_pos (hn.trans hk)
  have hq : (0 : ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have hr : (0 : ℝ) < k.choose n := by exact_mod_cast Nat.choose_pos hn
  have hc : (U.card.choose k : ℝ) * k.choose n =
      U.card.choose n * ((U.card - n).choose (k - n) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := U.card) hn
  unfold sliceMean
  rw [div_le_div_iff₀ hp hq]
  apply (mul_le_mul_iff_right₀ hr).mp
  linear_combination (U.card.choose n : ℝ) * hd + (∑ S ∈ U.powersetCard n, f S) * hc

/-- Increasing statistics have increasing means. -/
theorem sliceMean_mono (hn : n ≤ k) (hk : k ≤ U.card)
    (hf : ∀ S T, S ⊆ T → T ⊆ U → f S ≤ f T) :
    sliceMean U n f ≤ sliceMean U k f :=
  sliceMean_le_of_nested hn hk fun S _ T ht _ _ hs => hf S T hs ht

/-- Decreasing statistics have decreasing means. -/
theorem sliceMean_anti (hn : n ≤ k) (hk : k ≤ U.card)
    (hf : ∀ S T, S ⊆ T → T ⊆ U → f T ≤ f S) :
    sliceMean U k f ≤ sliceMean U n f := by
  have h := sliceMean_mono (f := fun S => -f S) hn hk
    (fun S T hs ht => neg_le_neg (hf S T hs ht))
  simpa only [sliceMean, sum_neg_distrib, neg_div, neg_le_neg_iff] using h

end ErdosSwarm.Erdos530Marginal
