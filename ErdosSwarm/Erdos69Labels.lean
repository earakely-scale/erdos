import ErdosSwarm.Erdos69Pattern

/-!
# Labels for products of the cancellation patterns

Base-seven digits give distinct dilation parameters. The shifts obtained by
projecting the labelled pattern cancel in the first six directions per block.
-/

namespace ErdosSwarm.Erdos69

/-- Two six-point choices for every block. -/
def PatternLabel : ℕ → Type
  | 0 => Unit
  | m + 1 => Fin 6 × Fin 6 × PatternLabel m

instance (m : ℕ) : Fintype (PatternLabel m) := by
  induction m with
  | zero => change Fintype Unit; infer_instance
  | succ m ih =>
    letI := ih
    change Fintype (Fin 6 × Fin 6 × PatternLabel m)
    infer_instance

theorem card_patternLabel (m : ℕ) : Fintype.card (PatternLabel m) = 36 ^ m := by
  induction m with
  | zero => change Fintype.card Unit = _; simp
  | succ m ih =>
    change Fintype.card (Fin 6 × Fin 6 × PatternLabel m) = _
    simp only [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]
    ring

/-- The dilation digit of a label, with the last block in the two low digits. -/
def labelDigit : (m : ℕ) → PatternLabel m → ℤ
  | 0, _ => 0
  | m + 1, (i, j, rest) => 49 * labelDigit m rest + 7 * patternDigit i + patternDigit j

/-- The affine offset of a label, in units of the primorial. -/
def labelOffset : (m : ℕ) → PatternLabel m → ℤ
  | 0, _ => 0
  | m + 1, (i, j, rest) =>
      49 * labelOffset m rest + 7 * (patternOffset124 i + 6 * m * patternDigit i) +
        (patternOffset356 j + 6 * m * patternDigit j)

/-- The sign of a label is the product of its constituent signs. -/
def labelSign : (m : ℕ) → PatternLabel m → ℤ
  | 0, _ => 1
  | m + 1, (i, j, rest) => patternSign i * (patternSign j * labelSign m rest)

private theorem patternDigit_bounds (i : Fin 6) : 0 ≤ patternDigit i ∧ patternDigit i ≤ 6 := by
  fin_cases i <;> decide

private theorem patternDigit_injective : Function.Injective patternDigit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [patternDigit]

theorem labelDigit_bounds (m : ℕ) (a : PatternLabel m) :
    0 ≤ labelDigit m a ∧ labelDigit m a < 49 ^ m := by
  induction m with
  | zero => simp [labelDigit]
  | succ m ih =>
    change Fin 6 × Fin 6 × PatternLabel m at a
    obtain ⟨i, j, r⟩ := a
    obtain ⟨hr0, hr⟩ := ih r
    obtain ⟨hi0, hi⟩ := patternDigit_bounds i
    obtain ⟨hj0, hj⟩ := patternDigit_bounds j
    simp only [labelDigit, pow_succ]
    omega

theorem labelDigit_injective (m : ℕ) : Function.Injective (labelDigit m) := by
  intro a b h
  induction m with
  | zero =>
    change Unit at a b
    exact Subsingleton.elim (α := Unit) a b
  | succ m ih =>
    change Fin 6 × Fin 6 × PatternLabel m at a b
    obtain ⟨i, j, r⟩ := a
    obtain ⟨i', j', r'⟩ := b
    obtain ⟨hi0, hi⟩ := patternDigit_bounds i
    obtain ⟨hj0, hj⟩ := patternDigit_bounds j
    obtain ⟨hi'0, hi'⟩ := patternDigit_bounds i'
    obtain ⟨hj'0, hj'⟩ := patternDigit_bounds j'
    simp only [labelDigit] at h
    have hmost : labelDigit m r = labelDigit m r' := by omega
    have hmid : patternDigit i = patternDigit i' := by omega
    have hlast : patternDigit j = patternDigit j' := by omega
    rw [ih hmost, patternDigit_injective hmid, patternDigit_injective hlast]

/-- The label with all digits zero. -/
def zeroPatternLabel : (m : ℕ) → PatternLabel m
  | 0 => ()
  | m + 1 => (0, 0, zeroPatternLabel m)

@[simp] theorem labelDigit_zeroPatternLabel (m : ℕ) : labelDigit m (zeroPatternLabel m) = 0 := by
  induction m <;> simp [labelDigit, zeroPatternLabel, patternDigit, *]

@[simp] theorem labelOffset_zeroPatternLabel (m : ℕ) : labelOffset m (zeroPatternLabel m) = 0 := by
  induction m <;> simp [labelOffset, zeroPatternLabel, patternOffset124, patternOffset356,
    patternDigit, *]

@[simp] theorem labelSign_zeroPatternLabel (m : ℕ) : labelSign m (zeroPatternLabel m) = 1 := by
  induction m <;> simp [labelSign, zeroPatternLabel, patternSign, *]

private theorem abs_patternSign (i : Fin 6) : |patternSign i| = 1 := by
  fin_cases i <;> decide

theorem abs_labelSign (m : ℕ) (a : PatternLabel m) : |labelSign m a| = 1 := by
  induction m with
  | zero => simp [labelSign]
  | succ m ih =>
    change Fin 6 × Fin 6 × PatternLabel m at a
    obtain ⟨i, j, r⟩ := a
    simp [labelSign, abs_mul, abs_patternSign, ih]

private theorem patternOffset124_bounds (i : Fin 6) :
    0 ≤ patternOffset124 i ∧ patternOffset124 i ≤ 6 * patternDigit i := by
  fin_cases i <;> decide

private theorem patternOffset356_bounds (i : Fin 6) :
    0 ≤ patternOffset356 i ∧ patternOffset356 i ≤ 6 * patternDigit i := by
  fin_cases i <;> decide

theorem labelOffset_bounds (m : ℕ) (a : PatternLabel m) :
    0 ≤ labelOffset m a ∧ labelOffset m a ≤ 6 * m * labelDigit m a := by
  induction m with
  | zero => simp [labelOffset, labelDigit]
  | succ m ih =>
    change Fin 6 × Fin 6 × PatternLabel m at a
    obtain ⟨i, j, r⟩ := a
    obtain ⟨hr, hr'⟩ := ih r
    obtain ⟨hi, hi'⟩ := patternOffset124_bounds i
    obtain ⟨hj, hj'⟩ := patternOffset356_bounds j
    have hdi := (patternDigit_bounds i).1
    have hdj := (patternDigit_bounds j).1
    have hdr := (labelDigit_bounds m r).1
    simp only [labelOffset, labelDigit, Nat.cast_succ]
    constructor
    · positivity
    · nlinarith

/-- After the cancelling directions, the zero label is the unique minimum shift. -/
theorem labelProjection_pos_of_ne_zero (m : ℕ) (j : ℤ) (hj : 6 * m < j)
    (a : PatternLabel m) (ha : a ≠ zeroPatternLabel m) :
    0 < j * labelDigit m a - labelOffset m a := by
  have hd : 0 < labelDigit m a := by
    refine lt_of_le_of_ne (labelDigit_bounds m a).1 ?_
    intro heq
    apply ha
    exact labelDigit_injective m (by simpa using heq.symm)
  have hstrict := mul_lt_mul_of_pos_right hj hd
  linarith [(labelOffset_bounds m a).2]

/-- Projection of the labelled pattern in one direction. -/
def projectedPattern {G : Type*} [AddCommGroup G] (m : ℕ) (j u : ℤ) (f : ℤ → G) (x : ℤ) : G :=
  ∑ a : PatternLabel m, labelSign m a • f (x + u * (j * labelDigit m a - labelOffset m a))

private theorem projectedPattern_succ {G : Type*} [AddCommGroup G]
    (m : ℕ) (j u : ℤ) (f : ℤ → G) (x : ℤ) :
    projectedPattern (m + 1) j u f x =
      signedShifts patternSign (fun i ↦ (7 * u) * ((j - 6 * m) * patternDigit i - patternOffset124 i))
        (signedShifts patternSign
          (fun i ↦ u * ((j - 6 * m) * patternDigit i - patternOffset356 i))
          (projectedPattern m j (49 * u) f)) x := by
  unfold projectedPattern signedShifts
  simp only [Finset.smul_sum, smul_smul]
  change (∑ a : Fin 6 × Fin 6 × PatternLabel m,
    labelSign (m + 1) a • f (x + u * (j * labelDigit (m + 1) a - labelOffset (m + 1) a))) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  simp only [labelSign, labelDigit, labelOffset]
  congr 2
  ring

/-- The labelled pattern has zero projection in its first `6 * m` directions. -/
theorem projectedPattern_eq_zero {G : Type*} [AddCommGroup G]
    (m : ℕ) (j u : ℤ) (f : ℤ → G) (x : ℤ) (hj : 0 < j) (hjm : j ≤ 6 * m) :
    projectedPattern m j u f x = 0 := by
  induction m generalizing u x with
  | zero => simp at hjm; omega
  | succ m ih =>
    rw [projectedPattern_succ]
    by_cases hprev : j ≤ 6 * (m : ℤ)
    · have hzero : projectedPattern m j (49 * u) f = fun _ ↦ 0 := by
        funext y
        exact ih _ y hprev
      simp [hzero, signedShifts]
    · exact signedShifts_cancel_six _ _ _ _ _ _ (lt_of_not_ge hprev)
        (by push_cast at hjm; linarith)

end ErdosSwarm.Erdos69
