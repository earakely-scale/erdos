import ErdosSwarm.Erdos30Ramp

/-!
# Squared row sizes with a shared difference budget

Apply the reflected ramp to Sidon sets with pairwise disjoint positive
differences. This finite bound applies to arbitrary row sizes, including
empty rows. One application is to counts in residue classes for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

private theorem row_algebra {L k S T : ℝ} (hL : 0 < L) (hk : 0 ≤ k) (ht : 0 ≤ T)
    (hlo : T ≤ Real.sqrt (2*k*L)) (hhi : Real.sqrt (2*k*L) ≤ T+1)
    (h : let J := L+T
         let D := J+T/3
         S * D^2 ≤ J^2 * (D + k * (J+T) * (4/(3*(T+1))))) :
    S ≤ L + 4/3 * Real.sqrt (2*k*L) + 2*k := by
  let x := Real.sqrt (2*k*L)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = 2*k*L := Real.sq_sqrt (by positivity)
  let J := L+T
  let D := J+T/3
  have hd : 0 < D := by unfold D J; positivity
  let a := 4/(3*(T+1))
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : J^2 ≤ (L + 2*x/3 + 2*k/9)*D := by
    have ht2 : T^2 ≤ x^2 := pow_le_pow_left₀ ht hlo 2
    have hdiff := mul_nonneg (sub_nonneg.mpr hlo) hd.le
    unfold x at hx2 ht2
    unfold D J at hdiff ⊢
    unfold x
    linarith only [hdiff, ht2, hx2, mul_nonneg hk ht]
  have h2 : J^2 * (J+T) ≤ D^2 * (L+4*T/3) := by
    unfold D J
    linarith only [mul_nonneg hL.le (sq_nonneg T), pow_nonneg ht 3]
  have h3 : (L+4*T/3)*k*a ≤ 2*x/3+16*k/9 := by
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    change x ≤ T+1 at hhi
    linarith only [hx2, mul_le_mul_of_nonneg_left hhi hx, hk]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  calc
    _ ≤ J^2 * (D + k * (J+T) * a) := h
    _ = J^2 * D + J^2 * (J+T) * (k*a) := by ring
    _ ≤ (L + 2*x/3 + 2*k/9)*D*D + D^2 * (L+4*T/3)*(k*a) :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hd.le)
        (mul_le_mul_of_nonneg_right h2 (mul_nonneg hk ha))
    _ ≤ (L + 4/3*x + 2*k)*D^2 := by
      linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg D)]

/-- A family of rows on L positions with no shared nonzero differences.
The error depends on the total number of marks, independently of the number
of rows. -/
theorem sum_sq_card_rows_le {ι : Type*} (s : Finset ι) (A : ι → Finset ℕ)
    {L : ℕ} (hA : ∀ r ∈ s, A r ⊆ Icc 1 L)
    (hS : ∀ r ∈ s, IsSidon (A r : Set ℕ))
    (hsep : ∀ r ∈ s, ∀ t ∈ s, ∀ a ∈ A r, ∀ b ∈ A r, ∀ c ∈ A t, ∀ d ∈ A t,
      a ≠ b → a+d = b+c → r = t) :
    let k := ∑ r ∈ s, ((A r).card : ℝ)
    ∑ r ∈ s, ((A r).card : ℝ)^2 ≤ L + 4/3 * Real.sqrt (2*k*L) + 2*k := by
  intro k
  have hk : 0 ≤ k := by unfold k; positivity
  by_cases h : L = 0
  · subst L
    have he (r) (hr : r ∈ s) : A r = ∅ :=
      eq_empty_of_forall_notMem fun a ha => by
        have := mem_Icc.mp (hA r hr ha)
        omega
    rw [sum_eq_zero fun r hr => by simp [he r hr]]
    positivity
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  let T := ⌊Real.sqrt (2*k*L)⌋₊
  obtain ⟨p,hp,hm,hmean,hsq⟩ := exists_ramp_kernel T
  have hw := linear_weight_rows s A hA hS hsep p hp hm
  dsimp only at hw
  rw [hmean, show (L : ℝ) + T + T - 2*(T/3) = L + T + T/3 by ring] at hw
  apply row_algebra hL hk (Nat.cast_nonneg T) (Nat.floor_le (Real.sqrt_nonneg _))
    (Nat.lt_floor_add_one _).le
  have hn : 0 ≤ k * (L+(T : ℝ)+T) := mul_nonneg hk (by positivity)
  exact hw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hsq hn)) (sq_nonneg _))

end ErdosSwarm.Erdos30
