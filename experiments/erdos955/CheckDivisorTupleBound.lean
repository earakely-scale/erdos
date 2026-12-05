import ErdosSwarm

/-! Root-import and endpoint checks for the finite analytic tuple bound. -/

namespace CheckDivisorTupleBound

open Finset ErdosSwarm.Erdos955

-- The two estimates can use one threshold, independent of all the window data.
example :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ (X Y M k : ℕ) (A B S Z : ℝ),
      0 < X → 0 < A → A ≤ B → 1 ≤ S → Z₀ ≤ Z → Y ≤ ⌊Z⌋₊ → M ≤ ⌊A⌋₊ →
      let R := (7 / 5 : ℝ) ^ 2 * X * (2 : ℝ) ^ k * (1 + Real.log (B * S / A)) *
        (1 + Real.log X) / (Real.log Z) ^ 2
      ((divisorWindowTuples X ⌊A⌋₊ ⌊B⌋₊ Y ⌊Z⌋₊ ⌊S⌋₊ k).card : ℝ) ≤ R ∧
      ((goodDivisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ Y ⌊Z⌋₊ ⌊S⌋₊ M k).card : ℝ) ≤ R := by
  obtain ⟨Zt, hZt, ht⟩ := exists_divisorWindowTuples_bound
  obtain ⟨Zg, _, hg⟩ := exists_goodDivisorWindowInputs_bound
  refine ⟨max Zt Zg, hZt.trans_le (le_max_left ..), ?_⟩
  intro X Y M k A B S Z hX hA hAB hS hZ hYZ hMA
  exact ⟨ht X Y k A B S Z hX hA hAB hS ((le_max_left ..).trans hZ),
    hg X Y M k A B S Z hX hA hAB hS ((le_max_right ..).trans hZ) hYZ hMA⟩

-- At (5.5, 7.5] the independent Python enumeration gives four eligible inputs and ten tuples.
example :
    goodDivisorWindowInputs 100 ⌊(11 / 2 : ℝ)⌋₊ ⌊(15 / 2 : ℝ)⌋₊ 2 ⌊(5 / 2 : ℝ)⌋₊
      ⌊(3 / 2 : ℝ)⌋₊ 1 2 = {21, 35, 77, 91} ∧
    (divisorWindowTuples 100 ⌊(11 / 2 : ℝ)⌋₊ ⌊(15 / 2 : ℝ)⌋₊ 2 ⌊(5 / 2 : ℝ)⌋₊
      ⌊(3 / 2 : ℝ)⌋₊ 2).card = 10 := by
  norm_num
  decide +kernel

-- When A=B and S=1, even the containing tuple set is empty. A larger S can admit tuples.
example :
    (divisorWindowTuples 100 5 5 2 2 1 3).card = 0 ∧
    (goodDivisorWindowInputs 100 5 5 2 2 2 1 3).card = 0 ∧
    (divisorWindowTuples 100 5 5 2 2 2 3).card = 47 := by decide +kernel

-- Each branch of U=max(Z,A/(v*S)) can exhaust the first-prime interval.
example :
    ((Ioc 3 (10 / 2)).filter (fun p : ℕ => p.Prime ∧ 10 < p * 2 * 1)) = ∅ ∧
    ((Ioc ⌊(11 / 2 : ℝ)⌋₊ (11 / 2)).filter (fun p : ℕ => p.Prime ∧ 4 < p * 2 * 1)) = ∅ := by
  rw [show ⌊(11 / 2 : ℝ)⌋₊ = 5 by norm_num]
  decide +kernel

-- The q interval is empty up through equality at the real upper bound.
example {X m p : ℕ} {Z : ℝ} (h : (X : ℝ) / (m * p : ℕ) ≤ Z) :
    (Ioc ⌊Z⌋₊ (X / (m * p))).filter Nat.Prime = ∅ := by
  rw [← Nat.floor_div_eq_div (K := ℝ) X (m * p), Ioc_eq_empty_of_le (Nat.floor_mono h), filter_empty]

#print axioms exists_divisorWindowTuples_bound
#print axioms exists_goodDivisorWindowInputs_bound

end CheckDivisorTupleBound
