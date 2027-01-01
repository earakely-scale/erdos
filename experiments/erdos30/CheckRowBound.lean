import ErdosSwarm

/-! The finite sum of squares estimate, including zero rows and zero width. -/

open ErdosSwarm.Erdos30 Finset

example {ι : Type*} (s : Finset ι) (A : ι → Finset ℕ)
    {L : ℕ} (hA : ∀ r ∈ s, A r ⊆ Icc 1 L)
    (hS : ∀ r ∈ s, IsSidon (A r : Set ℕ))
    (hsep : ∀ r ∈ s, ∀ t ∈ s, ∀ a ∈ A r, ∀ b ∈ A r, ∀ c ∈ A t, ∀ d ∈ A t,
      a ≠ b → a+d = b+c → r = t) :
    let k := ∑ r ∈ s, ((A r).card : ℝ)
    ∑ r ∈ s, ((A r).card : ℝ)^2 ≤ L + 4/3 * Real.sqrt (2*k*L) + 2*k :=
  sum_sq_card_rows_le s A hA hS hsep

example (L : ℕ) : (0 : ℝ) ≤ L := by
  have h := sum_sq_card_rows_le (∅ : Finset ℕ) (fun _ => ∅) (L := L)
    (by simp) (by simp) (by simp)
  simpa only [sum_empty, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using h

example (s : Finset ℕ) : (∑ _r ∈ s, (0 : ℝ)^2) ≤ 0 := by
  have h := sum_sq_card_rows_le s (fun _ => ∅) (L := 0)
    (by simp) (by simp [IsSidon]) (by simp)
  simpa only [card_empty, Nat.cast_zero, sum_const_zero, mul_zero, Real.sqrt_zero, add_zero] using h

#print axioms sum_sq_card_rows_le
#print axioms exists_ramp_kernel
