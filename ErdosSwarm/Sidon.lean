import FormalConjecturesForMathlib.Combinatorics.Basic

/-! # Cardinality bounds for Sidon sets in a natural interval -/

namespace ErdosSwarm

/-- The interval bound holds for every subset, including a Sidon subset. -/
theorem card_le_of_subset_Icc_one {S : Finset ℕ} {n : ℕ}
    (hS : S ⊆ Finset.Icc 1 n) : S.card ≤ n := by
  simpa only [Nat.card_Icc, Nat.reduceAdd, Nat.add_sub_cancel] using Finset.card_le_card hS

/-- Distinct-element pair sums of a Sidon set in `[1,n]` are distinct and lie in
`[3,2*n-1]`. -/
theorem sidon_card_mul_pred_div_two_le {S : Finset ℕ} {n : ℕ}
    (hS : IsSidon (S : Set ℕ)) (hSn : S ⊆ Finset.Icc 1 n) :
    S.card * (S.card - 1) / 2 ≤ 2 * n - 1 := by
  let pairs := (S ×ˢ S).filter fun p => p.1 < p.2
  let pairSum : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have mem_pairs {a b : ℕ} (h : (a, b) ∈ pairs) :
      (a ∈ S ∧ b ∈ S) ∧ a < b :=
    ⟨Finset.mem_product.mp (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
  have hinj : Set.InjOn pairSum (pairs : Set (ℕ × ℕ)) := by
    intro (a, b) hab (c, d) hcd heq
    obtain ⟨⟨ha, hb⟩, hab'⟩ := mem_pairs (Finset.mem_coe.mp hab)
    obtain ⟨⟨hc, hd⟩, hcd'⟩ := mem_pairs (Finset.mem_coe.mp hcd)
    rcases hS a ha c hc b hb d hd heq with ⟨rfl, rfl⟩ | ⟨had, hbc⟩
    · rfl
    · omega
  have hsum : pairs.image pairSum ⊆ Finset.Icc 3 (2 * n - 1) := by
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨ha, hb⟩, hab'⟩ := mem_pairs hab
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp (hSn ha)
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp (hSn hb)
    apply Finset.mem_Icc.mpr
    dsimp [pairSum]
    omega
  calc
    S.card * (S.card - 1) / 2 = pairs.card := by
      rw [← Nat.choose_two_right]
      exact (Finset.card_product_filter_lt (s := S)).symm
    _ = (pairs.image pairSum).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 3 (2 * n - 1)).card := Finset.card_le_card hsum
    _ ≤ 2 * n - 1 := by rw [Nat.card_Icc]; omega

end ErdosSwarm
