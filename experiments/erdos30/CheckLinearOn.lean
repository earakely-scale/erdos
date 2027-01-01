import ErdosSwarm

/-! Rank weights on a disconnected support and on windows of width zero. -/

open ErdosSwarm.Erdos30 Finset

example {A X : Finset ℕ} {T : ℕ} (hX : ∀ a ∈ A, ∀ i ≤ T, a+i ∈ X)
    (hT : T ≤ X.card) (hS : IsSidon (A : Set ℕ)) (p : ℕ → ℝ)
    (hp : ∀ i ≤ T, 0 ≤ p i) (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := X.card
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (A.card : ℝ)^2 * D^2 ≤
      J^2 * (D + A.card * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) :=
  linear_weight_bound_on hX hT hS p hp hm

example {A : Finset ℕ} {N T : ℕ} (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i)
    (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := N + (T : ℝ)
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (A.card : ℝ)^2 * D^2 ≤
      J^2 * (D + A.card * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) :=
  linear_weight_bound hA hS p hp hm

-- The two windows cover just four positions, including zero.
example (p : ℕ → ℝ)
    (hp : ∀ i ≤ 1, 0 ≤ p i) (hm : ∑ i ∈ range 2, p i = 1) :
    let D := 5 - 2 * ∑ i ∈ range 2, (i : ℝ) * p i
    2^2 * D^2 ≤ 4^2 * (D + 2 * 5 * ∑ i ∈ range 2, p i ^ 2) := by
  have hS : IsSidon (({0, 9} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc d hd he
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb hc hd
    omega
  have hx : ∀ a ∈ ({0, 9} : Finset ℕ), ∀ i ≤ 1, a + i ∈ ({0, 1, 9, 10} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have h := linear_weight_bound_on hx (by decide) hS p hp hm
  norm_num at h ⊢
  exact h

-- A point mass on a width-zero window allows X = A, even when A is empty.
example {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ)^2 * A.card^2 ≤ (A.card : ℝ)^2 * (A.card + (A.card : ℝ) * A.card) := by
  have hx : ∀ a ∈ A, ∀ i ≤ 0, a + i ∈ A := by simp
  simpa using linear_weight_bound_on hx (Nat.zero_le _) hS (fun _ => 1)
    (by simp) (by simp)

#print axioms linear_weight_bound_on
#print axioms linear_weight_bound
