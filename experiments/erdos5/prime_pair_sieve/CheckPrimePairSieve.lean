import ErdosSwarm

/-! Root-import checks for the conditional sieve hypothesis from a fixed-shift prime-pair bound.
The prime-pair upper bound is a hypothesis throughout; nothing here proves it. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace CheckPrimePairSieve

open ErdosSwarm.Erdos5

/-- The pair count `P(X, h)`: primes `p ≤ X` with `p + h` prime (cutoff on `p` alone). -/
example (X h : ℕ) : primePairCount X h =
    ((Finset.range (X + 1)).filter fun p => p.Prime ∧ (p + h).Prime).card := rfl

/-- **Main reduction, premise written out**: the assumed prime-pair bound with the step-1 weight
`W(h) = ∏_{p ∣ h, p > 2} (p - 1)/(p - 2)` gives `∃ K, SieveBound K`. -/
example (hP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ C * primePairWeight h * X / Real.log X ^ 2) :
    ∃ K : ℝ≥0, SieveBound K :=
  exists_sieveBound_of_primePairCount_le hP

/-- The same conclusion with `SieveBound` written out. -/
example (hP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ C * primePairWeight h * X / Real.log X ^ 2) :
    ∃ K : ℝ≥0, ∀ a b : ℝ, a < b → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      (empiricalGapLaw N : Measure ℝ).real (Ioo a b) ≤ K * (b - a) + η :=
  exists_sieveBound_of_primePairCount_le hP

/-- **Conditional literal FC result** under the same assumed prime-pair bound. -/
example (hP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ C * primePairWeight h * X / Real.log X ^ 2) :
    type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci :=
  erdos_ricci_of_primePairCount_le hP

/-- The FC conclusion written out. -/
example (hP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ C * primePairWeight h * X / Real.log X ^ 2) :
    0 < volume _root_.Erdos5.limitPointSet :=
  erdos_ricci_of_primePairCount_le hP

/-- The general reduction: any weight with window sums `O(L + log (H + L))`. -/
example (W : ℕ → ℝ) (C : ℝ) : PrimePairBound W C ↔ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h →
    (h : ℝ) ≤ Real.log X ^ 2 → (primePairCount X h : ℝ) ≤ C * W h * X / Real.log X ^ 2 := Iff.rfl

example (W : ℕ → ℝ) (A B : ℝ) : WindowSumBound W A B ↔ ∀ H L : ℕ,
    ∑ h ∈ Finset.Ioc H (H + L), W h ≤ A * L + B * (1 + Real.log ((H + L : ℕ) : ℝ)) := Iff.rfl

example {W : ℕ → ℝ} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hW : WindowSumBound W A B) (hP : PrimePairBound W C) : ∃ K : ℝ≥0, SieveBound K :=
  exists_sieveBound_of_primePairBound hA hB hC hW hP

/-- The step-1 weight (t-39b4672004) satisfies the window bound with `A = 6`, `B = 3`. -/
example : WindowSumBound primePairWeight 6 3 := windowSumBound_primePairWeight

-- Concrete pair counts.

-- `X = 10`, `h = 2`: the pairs (3, 5) and (5, 7)
example : primePairCount 10 2 = 2 := by decide
-- prime cutoff `X = 5` counts `p = 5`; composite cutoff `X = 4` does not
example : primePairCount 5 2 = 2 := by decide
example : primePairCount 4 2 = 1 := by decide
-- prime cutoff `X = 7` counts (7, 11) for `h = 4`; composite cutoff `X = 6` does not
example : primePairCount 7 4 = 2 := by decide
example : primePairCount 6 4 = 1 := by decide
-- odd shift: only `p = 2` can count; `2 + 7 = 9` is composite, `2 + 9 = 11` is prime
example : primePairCount 30 7 = 0 := by decide
example : primePairCount 30 9 = 1 := by decide
-- a short interval of shifts `0 < h ≤ 4` at `X = 10`: 1 + 2 + 1 + 2
example : ∑ h ∈ Finset.Ioc 0 4, primePairCount 10 h = 6 := by decide

-- The finite prefix bound.

example (N h : ℕ) : ((Finset.range (N + 1)).filter fun n => primeGap n = h).card ≤
    primePairCount (Nat.nth Nat.Prime N) h :=
  card_primeGap_eq_le_primePairCount N h

example (a b : ℝ) (N M : ℕ) (hM : 2 ≤ M) :
    ((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ Ioo a b).card ≤
      M + ∑ h ∈ Finset.Ioc ⌊max a 0 * Real.log M⌋₊ ⌊b * Real.log N⌋₊,
        primePairCount (Nat.nth Nat.Prime N) h :=
  card_normalizedGap_mem_Ioo_le a b N M hM

/-- A window crossing zero, `(a, b) = (-1, 2)`: the shifts run over `(0, ⌊2 log N⌋]`. -/
example (N M : ℕ) (hM : 2 ≤ M) :
    ((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ Ioo (-1) 2).card ≤
      M + ∑ h ∈ Finset.Ioc 0 ⌊2 * Real.log N⌋₊, primePairCount (Nat.nth Nat.Prime N) h := by
  simpa using card_normalizedGap_mem_Ioo_le (-1) 2 N M hM

/-- A window with `b ≤ 0`, `(a, b) = (-2, 0)`: no shifts, so only the `M` discarded indices. -/
example (N M : ℕ) (hM : 2 ≤ M) :
    ((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ Ioo (-2) 0).card ≤
      M := by
  simpa using card_normalizedGap_mem_Ioo_le (-2) 0 N M hM

#print axioms card_normalizedGap_mem_Ioo_le
#print axioms exists_sieveBound_of_primePairBound
#print axioms exists_sieveBound_of_primePairCount_le
#print axioms erdos_ricci_of_primePairCount_le

end CheckPrimePairSieve
