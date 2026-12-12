import ErdosSwarm

/-! The second-moment exponent of a radix digit family, restated with the literal ordered
representation counts `sumRep`, and the root `λ` for four alphabets. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

private noncomputable def C (q : ℕ) (D : Finset ℕ) (h : ℕ) : ℕ :=
  ∑ s ∈ range (2 * q), sumRep (D : Set ℕ) s * sumRep (D : Set ℕ) (s + h)

-- `λ` is `a` when `b c = 0`, and the Perron root of `((a, b), (c, d))` otherwise.
example (q : ℕ) (D : Finset ℕ) :
    digitMomentRoot q D =
      if 2 * C q D 1 * C q D q = 0 then (C q D 0 : ℝ) else
        ((C q D 0 : ℝ) + (C q D (q - 1) + C q D (q + 1) : ℕ) +
          Real.sqrt (((C q D 0 : ℝ) - (C q D (q - 1) + C q D (q + 1) : ℕ)) ^ 2 +
            4 * (2 * C q D 1 : ℕ) * (C q D q : ℕ))) / 2 := by
  simp only [digitMomentRoot, transferRoot, C, two_mul, digitSumCorrelation, cnt_eq_sumRep]

-- Two-sided bounds at every positive cutoff, with constants independent of `X`.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) (hD : D ⊆ range q) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ X : ℕ, 0 < X →
      c₁ * digitMomentRoot q D ^ Nat.log q X ≤
          ((∑ n ∈ range X, sumRep (digitFamily q D) n ^ 2 : ℕ) : ℝ) ∧
        ((∑ n ∈ range X, sumRep (digitFamily q D) n ^ 2 : ℕ) : ℝ) ≤
          c₂ * digitMomentRoot q D ^ Nat.log q X :=
  digitSecondMoment_bounds hq h0 hD

-- The same bounds with the explicit constants `1 / (λ (1 + w/2))` and `λ`.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) (hD : D ⊆ range q) (X : ℕ)
    (hX : 0 < X) :
    (1 / (digitMomentRoot q D * (1 + digitMomentWeight q D / 2))) *
        digitMomentRoot q D ^ Nat.log q X ≤
          ((∑ n ∈ range X, sumRep (digitFamily q D) n ^ 2 : ℕ) : ℝ) ∧
      ((∑ n ∈ range X, sumRep (digitFamily q D) n ^ 2 : ℕ) : ℝ) ≤
        digitMomentRoot q D * digitMomentRoot q D ^ Nat.log q X :=
  digitSecondMoment_bounds_explicit hq h0 hD X hX

-- The exponent along all natural cutoffs.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ D) (hD : D ⊆ range q) :
    Tendsto (fun X : ℕ =>
        Real.log ((∑ n ∈ range X, sumRep (digitFamily q D) n ^ 2 : ℕ) : ℝ) / Real.log X)
      atTop (𝓝 (Real.log (digitMomentRoot q D) / Real.log q)) :=
  tendsto_log_digitSecondMoment_div_log hq h0 hD

-- The transfer identity `E_k + w H_k = λ^k` and the comparison `E_k ≤ λ^k ≤ (1 + w/2) E_k`.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (k : ℕ) :
    ((digitBlock q D k).addEnergy (digitBlock q D k) : ℝ) +
        digitMomentWeight q D *
          ((∑ n ∈ range (q ^ k), sumRep (digitBlock q D k : Set ℕ) n *
            sumRep (digitBlock q D k : Set ℕ) (q ^ k + n) : ℕ) : ℝ) =
      digitMomentRoot q D ^ k := by
  simpa only [digitBlockEnergy, digitBlockOverlap, cnt_eq_sumRep] using
    digitBlockEnergy_weighted_eq_pow hq hD k

-- The singleton alphabet `{0}` in every radix: `λ = 1`.
example {q : ℕ} (hq : 2 ≤ q) : digitMomentRoot q {0} = 1 := by
  have hc (t : ℕ) : cnt {0} t = if t = 0 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · decide
    · rw [if_neg ht.ne', cnt, card_eq_zero, filter_eq_empty_iff]
      intro x hx
      rw [mem_singleton] at hx
      subst hx
      simp only [zero_le, Nat.sub_zero, mem_singleton, true_and]
      exact ht.ne'
  have hC (h : ℕ) : digitSumCorrelation q {0} h = if h = 0 then 1 else 0 := by
    rw [digitSumCorrelation, sum_eq_single 0]
    · simp only [hc, zero_add, if_true, one_mul]
    · intro t _ ht
      simp only [hc, if_neg ht, zero_mul]
    · intro h0
      exact absurd (mem_range.mpr (by omega)) h0
  rw [digitMomentRoot, transferRoot_of_eq] <;> simp [hC]

-- The full binary alphabet: the family is `ℕ`, the rows are `((6, 8), (1, 4))` and `λ = 8`.
example : digitMomentRoot 2 {0, 1} = 8 := by
  have h : (digitSumCorrelation 2 {0, 1} 0, 2 * digitSumCorrelation 2 {0, 1} 1,
      digitSumCorrelation 2 {0, 1} 2,
      digitSumCorrelation 2 {0, 1} (2 - 1) + digitSumCorrelation 2 {0, 1} (2 + 1)) =
      (6, 8, 1, 4) := by decide
  simp only [Prod.mk.injEq] at h
  rw [digitMomentRoot, h.1, h.2.1, h.2.2.1, h.2.2.2,
    transferRoot_of_ne (s := 6) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- Hence `log M(X) / log X → 3` for the binary family, as `M(X) ≍ X³`.
example : Tendsto (fun X : ℕ =>
      Real.log ((∑ n ∈ range X, sumRep (digitFamily 2 {0, 1}) n ^ 2 : ℕ) : ℝ) / Real.log X)
    atTop (𝓝 3) := by
  have h8 : digitMomentRoot 2 {0, 1} = 2 ^ 3 := by
    have h : (digitSumCorrelation 2 {0, 1} 0, 2 * digitSumCorrelation 2 {0, 1} 1,
        digitSumCorrelation 2 {0, 1} 2,
        digitSumCorrelation 2 {0, 1} (2 - 1) + digitSumCorrelation 2 {0, 1} (2 + 1)) =
        (6, 8, 1, 4) := by decide
    simp only [Prod.mk.injEq] at h
    rw [digitMomentRoot, h.1, h.2.1, h.2.2.1, h.2.2.2,
      transferRoot_of_ne (s := 6) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlim : Real.log (digitMomentRoot 2 {0, 1}) / Real.log ((2 : ℕ) : ℝ) = 3 := by
    rw [h8, Real.log_pow]
    push_cast
    rw [mul_div_assoc, div_self h2, mul_one]
  have hl := tendsto_log_digitSecondMoment_div_log (q := 2) (D := {0, 1}) le_rfl (by decide)
    (by decide)
  rw [hlim] at hl
  exact hl

-- The ternary alphabet `{0, 2}`: the rows are `((6, 0), (0, 5))`, so `b c = 0` and `λ = 6`.
example : digitMomentRoot 3 {0, 2} = 6 := by
  have h : (digitSumCorrelation 3 {0, 2} 0, 2 * digitSumCorrelation 3 {0, 2} 1,
      digitSumCorrelation 3 {0, 2} 3) = (6, 0, 0) := by decide
  simp only [Prod.mk.injEq] at h
  rw [digitMomentRoot, h.2.1, transferRoot_of_eq (by norm_num), h.1]
  norm_num

-- Base five with digits `{0, 1, 3}`: `λ = (19 + √281)/2`, and the moment is the base-five one.
example : digitMomentRoot 5 {0, 1, 3} = (19 + Real.sqrt 281) / 2 := digitMomentRoot_baseFive

example (X : ℕ) : digitSecondMoment 5 {0, 1, 3} X = baseFiveSecondMoment X := by
  rw [digitSecondMoment_baseFive]

/-- info: 'ErdosSwarm.Erdos28Windows.digitSecondMoment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitSecondMoment_bounds

/-- info: 'ErdosSwarm.Erdos28Windows.digitSecondMoment_bounds_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitSecondMoment_bounds_explicit

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_log_digitSecondMoment_div_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_log_digitSecondMoment_div_log

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockEnergy_weighted_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockEnergy_weighted_eq_pow

/-- info: 'ErdosSwarm.Erdos28Windows.digitMomentRoot_baseFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitMomentRoot_baseFive
