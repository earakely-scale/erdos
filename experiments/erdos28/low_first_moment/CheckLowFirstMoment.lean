import ErdosSwarm

/-! # Summable logarithmic weight and logarithmic density for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset Real
open scoped Classical Pointwise Topology

local notation "M(" A "," X ")" => ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ)

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {C α : ℝ}
    (hC : 0 < C) (hα : 0 ≤ α) (hhalf : α < 1 / 2) :
    Summable fun X : ℕ =>
      if 3 ≤ X ∧ M(A,X) ≤ 2 * X + C * √(X : ℝ) * (log X) ^ α
      then 1 / ((X : ℝ) * log X) else 0 := by
  exact (summable_lowFirstMomentCutoff A hA hC hα hhalf).congr fun _ => ite_cond_congr rfl

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {C α : ℝ}
    (hC : 0 < C) (hα : 0 ≤ α) (hhalf : α < 1 / 2) :
    Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter (fun X =>
      3 ≤ X ∧ M(A,X) ≤ 2 * X + C * √(X : ℝ) * (log X) ^ α), 1 / (X : ℝ)) / log Y)
      atTop (𝓝 0) := by
  apply (tendsto_lowFirstMomentCutoff_logDensity A hA hC hα hhalf).congr
  intro Y
  apply congrArg (fun t : ℝ => t / log Y)
  apply sum_congr _ fun _ _ => rfl
  ext X
  simp only [mem_filter, LowFirstMomentCutoff]

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {C : ℝ} (hC : 0 < C) :
    let P := fun X : ℕ => 3 ≤ X ∧ M(A,X) ≤ 2 * X + C * √(X : ℝ)
    (Summable fun X : ℕ => if P X then 1 / ((X : ℝ) * log X) else 0) ∧
      Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter P, 1 / (X : ℝ)) / log Y)
        atTop (𝓝 0) := lowFirstMomentCutoff_sqrt A hA hC

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {C : ℝ} (hC : 0 < C) :
    let P := LowFirstMomentCutoff A C (1 / 4)
    (Summable fun X : ℕ => if P X then 1 / ((X : ℝ) * log X) else 0) ∧
      Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter P, 1 / (X : ℝ)) / log Y)
        atTop (𝓝 0) := lowFirstMomentCutoff_log_quarter A hA hC

-- For the full basis, X = 4 meets the fixed threshold with equality, since 10 = 8 + 2.
example : LowFirstMomentCutoff Set.univ 1 0 4 := by
  norm_num [LowFirstMomentCutoff, sum_range_succ, sumRep_def]

example : ¬ LowFirstMomentCutoff Set.univ 1 0 5 := by
  have hs : √(5 : ℝ) < 5 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
  norm_num [LowFirstMomentCutoff, sum_range_succ, sumRep_def]
  linarith

example (A : Set ℕ) (C α : ℝ) : ¬ LowFirstMomentCutoff A C α 2 := by
  exact fun h => (by decide : ¬ 3 ≤ 2) h.1

-- The block starting at 9 can contain a low cutoff even though 9 is high.
private def gapBasis : Set ℕ := fun n => n ≤ 4 ∨ 10 ≤ n

example : (gapBasis + gapBasis)ᶜ.Finite ∧
    ¬ LowFirstMomentCutoff gapBasis 2 0 (fourAdicCutoff 1) ∧ LowFirstMomentCutoff gapBasis 2 0 10 := by
  constructor
  · apply (Set.finite_lt_nat 10).subset
    intro n hn
    change n < 10
    by_contra! h
    have h0 : 0 ∈ gapBasis := Or.inl (by decide)
    have hnA : n ∈ gapBasis := Or.inr h
    exact hn (by simpa using Set.add_mem_add h0 hnA)
  · let r (s : ℕ) := ((antidiagonal s).filter fun p =>
      (p.1 ≤ 4 ∨ 10 ≤ p.1) ∧ (p.2 ≤ 4 ∨ 10 ≤ p.2)).card
    have hr (s : ℕ) : sumRep gapBasis s = r s := by rw [sumRep_def]; congr
    have hm : (∑ s ∈ range 9, sumRep gapBasis s : ℕ) = 25 ∧
        (∑ s ∈ range 10, sumRep gapBasis s : ℕ) = 25 := by
      simp only [hr]
      decide +kernel
    change ¬ LowFirstMomentCutoff gapBasis 2 0 9 ∧ LowFirstMomentCutoff gapBasis 2 0 10
    have hroot : (3 : ℝ) ≤ √10 := le_sqrt_of_sq_le (by norm_num)
    norm_num [LowFirstMomentCutoff, hm.1, hm.2, -sumRep_def]
    linarith

#print axioms summable_lowFirstMomentCutoff
#print axioms tendsto_lowFirstMomentCutoff_logDensity
#print axioms lowFirstMomentCutoff_sqrt
#print axioms lowFirstMomentCutoff_log_quarter
