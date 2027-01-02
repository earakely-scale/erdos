import ErdosSwarm

/-! Tests for Erdős #30. -/

open Finset ErdosSwarm.Erdos30

example {A X : Finset ℕ} {T : ℕ}
    (hX : ∀ a ∈ A, ∀ i ≤ T, a+i ∈ X) (hT : T ≤ X.card)
    (hS : IsSidon (A : Set ℕ)) (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i)
    (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := X.card
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    ∃ w : ℕ → ℝ, (∀ x ∈ X, 0 ≤ w x) ∧
      (∑ x ∈ X, w x) = A.card * D ∧
      (∀ B ⊆ A, ∀ Y ⊆ X, (∀ a ∈ B, ∀ i ≤ T, a+i ∈ Y) →
        B.card * D ≤ ∑ x ∈ Y, w x) ∧
      (∑ x ∈ X, w x ^ 2) ≤ J * (D + A.card * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) :=
  exists_linear_weight_mass hX hT hS p hp hm

#print axioms ErdosSwarm.Erdos30.exists_linear_weight_mass

-- With T = 0 the whole mass of every subset is retained there.
example {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    ∃ w : ℕ → ℝ, ∀ B ⊆ A, (B.card:ℝ)*A.card ≤ ∑ x ∈ B, w x := by
  obtain ⟨w,_,_,h,_⟩ := exists_linear_weight_mass (A := A) (X := A) (T := 0)
    (by simp) (Nat.zero_le _) hS (fun _ => 1) (by simp) (by simp)
  refine ⟨w, fun B hB => ?_⟩
  simpa using h B hB B hB (by simp)
