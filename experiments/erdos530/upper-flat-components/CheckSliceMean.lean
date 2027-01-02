import ErdosSwarm

/-! Uniform means over nested samples, including the extreme sizes. -/

open Finset ErdosSwarm.Erdos530Marginal

variable {U : Finset ℕ} {n k : ℕ} {f g : Finset ℕ → ℝ}

example (hn : n ≤ k) (hk : k ≤ U.card)
    (h : ∀ S ⊆ U, ∀ T ⊆ U, S.card = n → T.card = k → S ⊆ T → f S ≤ g T) :
    sliceMean U n f ≤ sliceMean U k g :=
  sliceMean_le_of_nested hn hk h

example (hn : n ≤ k) (hk : k ≤ U.card)
    (hf : ∀ S T, S ⊆ T → T ⊆ U → f S ≤ f T) :
    sliceMean U n f ≤ sliceMean U k f :=
  sliceMean_mono hn hk hf

example (hn : n ≤ k) (hk : k ≤ U.card)
    (hf : ∀ S T, S ⊆ T → T ⊆ U → f T ≤ f S) :
    sliceMean U k f ≤ sliceMean U n f :=
  sliceMean_anti hn hk hf

example (U : Finset ℕ) (f : Finset ℕ → ℝ) :
    sliceMean U 0 f = f ∅ ∧ sliceMean U U.card f = f U := by
  simp [sliceMean]

/-- Both extremes at once: `n = 0` and `k = #U`, for two different signed statistics. -/
example (U : Finset ℕ) (f g : Finset ℕ → ℝ) (h : f ∅ ≤ g U) :
    sliceMean U 0 f ≤ sliceMean U U.card g :=
  sliceMean_le_of_nested (Nat.zero_le _) le_rfl fun S _ T ht hs hT _ => by
    rwa [card_eq_zero.mp hs, eq_of_subset_of_card_le ht hT.ge]

/-- Equal sizes: only `S = T` is compared. -/
example (hk : k ≤ U.card) (h : ∀ S ⊆ U, S.card = k → f S ≤ g S) :
    sliceMean U k f ≤ sliceMean U k g :=
  sliceMean_le_of_nested le_rfl hk fun S hS T _ hs hT hST => by
    rw [← eq_of_subset_of_card_le hST (hT.trans hs.symm).le]
    exact h S hS hs

#print axioms sliceMean_le_of_nested
#print axioms sliceMean_mono
#print axioms sliceMean_anti
