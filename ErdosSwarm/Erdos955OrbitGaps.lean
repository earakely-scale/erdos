import ErdosSwarm.Erdos955OrbitPolynomials

/-!
# Bounded gaps and odd returns in finite aliquot orbits

For two orbit times `i < j`, a signed gap `d` gives the polynomial
`X j - X i - C d`. Its restriction to the alternating line has constant term
`-d` and linear coefficient `(-1)^j - (-1)^i`. Thus every nonzero gap, and
every zero gap between opposite parities, has upper Buck density zero.
-/

namespace ErdosSwarm.Erdos955

open _root_.Erdos955 (s)

/-- Starts with two values through time `k` at distance at most `H`, where
the values differ or the times have opposite parity. -/
def aliquotBoundedGapSet (k H : ℕ) : Set ℕ :=
  {n | ∃ i j : ℕ, i < j ∧ j ≤ k ∧ |(s^[j] n : ℤ) - s^[i] n| ≤ (H : ℤ) ∧
    (s^[j] n ≠ s^[i] n ∨ i % 2 ≠ j % 2)}

/-- Starts with a return after an odd number of steps, from any entry time
`e` for which the return is visible by time `k`. -/
def aliquotOddReturnSet (k : ℕ) : Set ℕ :=
  {n | ∃ e ℓ : ℕ, Odd ℓ ∧ e + ℓ ≤ k ∧ s^[e + ℓ] n = s^[e] n}

private theorem hasBuckDensityZero_signed_gap {k : ℕ} (i j : Fin (k + 1)) (d : ℤ)
    (hd : d ≠ 0 ∨ i.val % 2 ≠ j.val % 2) :
    HasBuckDensityZero {n : ℕ | (s^[j.val] n : ℤ) - s^[i.val] n = d} := by
  let F : MvPolynomial (Fin (k + 1)) ℤ := .X j - .X i - .C d
  have hF : alternatingOrbitPolynomial k F ≠ 0 := by
    intro h
    simp only [F, alternatingOrbitPolynomial, map_sub, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_C] at h
    have h0 : d = 0 := by
      simpa using congrArg (Polynomial.eval (0 : ℤ)) h
    have h1 : (-1 : ℤ) ^ j.val = (-1 : ℤ) ^ i.val := by
      simpa [h0, sub_eq_zero] using congrArg (Polynomial.eval (1 : ℤ)) h
    have heven : Even j.val ↔ Even i.val := by
      simp only [← neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1), h1]
    rw [Nat.even_iff, Nat.even_iff] at heven
    omega
  simpa [aliquotOrbitEval, F, sub_eq_zero] using
    hasBuckDensityZero_aliquotOrbitEval_eq_zero F hF

/-- For all fixed bounds on time and gap size, the starts exhibiting a bounded
gap between distinct values or between opposite-parity times are Buck null. -/
theorem hasBuckDensityZero_aliquotBoundedGapSet (k H : ℕ) :
    HasBuckDensityZero (aliquotBoundedGapSet k H) := by
  let gaps (p : Fin (k + 1) × Fin (k + 1)) :=
    (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun d => d ≠ 0 ∨ p.1.val % 2 ≠ p.2.val % 2)
  let E (p : Fin (k + 1) × Fin (k + 1)) (d : ℤ) : Set ℕ :=
    {n | (s^[p.2.val] n : ℤ) - s^[p.1.val] n = d}
  have hpair (p) : HasBuckDensityZero (⋃ d ∈ gaps p, E p d) :=
    hasBuckDensityZero_biUnion_finset (gaps p) (E p) fun d hd =>
      hasBuckDensityZero_signed_gap p.1 p.2 d (Finset.mem_filter.mp hd).2
  apply (hasBuckDensityZero_biUnion_finset Finset.univ _ (fun p _ => hpair p)).mono
  rintro n ⟨i, j, hij, hj, hdist, hdiff⟩
  let p : Fin (k + 1) × Fin (k + 1) := (⟨i, by omega⟩, ⟨j, by omega⟩)
  let d : ℤ := (s^[j] n : ℤ) - s^[i] n
  refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨d, ?_, rfl⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hdist), ?_⟩
  rcases hdiff with hne | hpar
  · exact Or.inl (sub_ne_zero.mpr (by exact_mod_cast hne))
  · exact Or.inr hpar

/-- Starts with an odd return of any length after any entry time through a
fixed horizon have upper Buck density zero. -/
theorem hasBuckDensityZero_aliquotOddReturnSet (k : ℕ) :
    HasBuckDensityZero (aliquotOddReturnSet k) := by
  apply (hasBuckDensityZero_aliquotBoundedGapSet k 0).mono
  rintro n ⟨e, ℓ, ⟨t, ht⟩, htime, hret⟩
  exact ⟨e, e + ℓ, by omega, htime, by simp [hret], Or.inr (by omega)⟩

end ErdosSwarm.Erdos955
