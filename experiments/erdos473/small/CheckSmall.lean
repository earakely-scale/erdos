import ErdosSwarm

/-! Check the finite prime-sum theorem and its two endpoint lengths. -/

open ErdosSwarm.Erdos473

example : ∀ n : ℕ, 2 ≤ n → n ≤ 20 → ∃ a : Fin n ≃ Fin n, ∀ k : Fin n, ∀ h : k.val + 1 < n,
    ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime :=
  small

example : ∃ a : Fin 2 ≃ Fin 2, ∀ k : Fin 2, ∀ h : k.val + 1 < 2,
    ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime :=
  small 2 (by decide) (by decide)

example : ∃ a : Fin 20 ≃ Fin 20, ∀ k : Fin 20, ∀ h : k.val + 1 < 20,
    ((a k).val + 1 + ((a ⟨k.val + 1, h⟩).val + 1)).Prime :=
  small 20 (by decide) (by decide)

#print axioms ErdosSwarm.Erdos473.of_injective
#print axioms ErdosSwarm.Erdos473.small
