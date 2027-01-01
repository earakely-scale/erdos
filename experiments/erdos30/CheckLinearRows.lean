import ErdosSwarm

/-! One charge for all rows, including two overlapping intervals of marks. -/

open ErdosSwarm.Erdos30 Finset

example {ι : Type*} (s : Finset ι) (A : ι → Finset ℕ)
    {N T : ℕ} (hA : ∀ r ∈ s, A r ⊆ Icc 1 N)
    (hS : ∀ r ∈ s, IsSidon (A r : Set ℕ))
    (hsep : ∀ r ∈ s, ∀ t ∈ s, ∀ a ∈ A r, ∀ b ∈ A r, ∀ c ∈ A t, ∀ d ∈ A t,
      a ≠ b → a+d = b+c → r = t)
    (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i) (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := N + (T : ℝ)
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (∑ r ∈ s, ((A r).card : ℝ)^2) * D^2 ≤
      J^2 * (D + (∑ r ∈ s, ((A r).card : ℝ)) * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) :=
  linear_weight_rows s A hA hS hsep p hp hm

example {ι : Type*} (s : Finset ι) (A : ι → Finset ℕ)
    {X : Finset ℕ} {T : ℕ} (hX : ∀ r ∈ s, ∀ a ∈ A r, ∀ i ≤ T, a+i ∈ X)
    (hT : T ≤ X.card) (hS : ∀ r ∈ s, IsSidon (A r : Set ℕ))
    (hsep : ∀ r ∈ s, ∀ t ∈ s, ∀ a ∈ A r, ∀ b ∈ A r, ∀ c ∈ A t, ∀ d ∈ A t,
      a ≠ b → a+d = b+c → r = t)
    (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i) (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := X.card
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (∑ r ∈ s, ((A r).card : ℝ)^2) * D^2 ≤
      J^2 * (D + (∑ r ∈ s, ((A r).card : ℝ)) * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) :=
  linear_weight_rows_on s A hX hT hS hsep p hp hm

example {A : Finset ℕ} {N T : ℕ} (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i)
    (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := N + (T : ℝ)
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (A.card : ℝ)^2 * D^2 ≤
      J^2 * (D + A.card * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) :=
  linear_weight_bound hA hS p hp hm

private def row (r : ℕ) : Finset ℕ := {1,r+2}

example (p : ℕ → ℝ) (hp : ∀ i ≤ 1, 0 ≤ p i) (hm : ∑ i ∈ range 2, p i = 1) :
    let D := 5 - 2 * ∑ i ∈ range 2, (i : ℝ) * p i
    8 * D^2 ≤ 4^2 * (D + 4 * 5 * ∑ i ∈ range 2, p i ^ 2) := by
  have ha : ∀ r ∈ range 2, row r ⊆ Icc 1 3 := by
    intro r hr a ha
    simp only [mem_range, row, mem_insert, mem_singleton, mem_Icc] at hr ha ⊢
    omega
  have hs : ∀ r ∈ range 2, IsSidon (row r : Set ℕ) := by
    intro r _
    simp only [IsSidon, mem_coe, row, mem_insert, mem_singleton]
    intros
    omega
  have h := linear_weight_rows (range 2) row (T := 1) ha hs (by
    simp only [row, mem_insert, mem_singleton]
    intros
    omega) p hp hm
  norm_num [row, sum_range_succ] at h ⊢
  exact h

example : (0 : ℝ) ≤ 0 := by
  have h := linear_weight_rows (range 1) (fun _ => ∅) (N := 0) (T := 0)
    (by simp) (by simp [IsSidon]) (by simp) (fun _ => 1) (by simp) (by simp)
  simpa only [sum_range_one, card_empty, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, zero_mul] using h

#print axioms linear_weight_rows_on
#print axioms linear_weight_rows
#print axioms linear_weight_bound
