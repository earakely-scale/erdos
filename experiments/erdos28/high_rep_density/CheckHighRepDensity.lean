import ErdosSwarm

/-! # Cutoffs and upper natural density for the four-representation bound -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example (A : Set ℕ) (M N : ℕ) (hM : ∀ s < 2 * N, sumRep A s ≤ M) :
    (prefixCount A N) ^ 2 ≤ 2 * N * M :=
  prefixCount_sq_le_of_sumRep_le A M N hM

example (A : Set ℕ) (M N : ℕ) (hM : ∀ s < 2 * N, sumRep A s ≤ M)
    (hN : (8 * (M + 1)) ^ 2 ≤ N) (hm : 9 * N ≤ 4 * (prefixCount A N) ^ 2) :
    2 * N ≤ 32 * (M + 1) ^ 2 * ((range (2 * N)).filter (fun s => 4 ≤ sumRep A s)).card :=
  four_le_sumRep_count_of_dense_prefix A M N hM hN hm

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    ∃ᶠ X : ℕ in atTop,
      X ≤ 32 * (M + 1) ^ 2 * ((range X).filter (fun s => 4 ≤ sumRep A s)).card :=
  frequently_four_le_sumRep_count A hA M hM

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (M : ℕ) (hM : ∀ s, sumRep A s ≤ M) :
    0 < 1 / (32 * ((M : ℝ) + 1) ^ 2) ∧
      1 / (32 * ((M : ℝ) + 1) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.upperDensity :=
  ⟨by positivity, one_div_le_upperDensity_four_le_sumRep A hA M hM⟩

-- At M = 4, both numerical thresholds allow equality at N = 1600 and m = 60.
example (A : Set ℕ) (hM : ∀ s < 3200, sumRep A s ≤ 4) (hm : 60 ≤ prefixCount A 1600) :
    3200 ≤ 800 * ((range 3200).filter (fun s => 4 ≤ sumRep A s)).card := by
  apply four_le_sumRep_count_of_dense_prefix A 4 1600 hM (by decide)
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm 2)

-- Below 3, the diagonal 1+1 and the two orientations of 0+2 already give three
-- representations of 2. The first sum with four is 3, which enters at cutoff 4.
private def four : Finset ℕ := {0, 1, 2, 3}

example : ((range 3).filter (fun s => 4 ≤ sumRep (four : Set ℕ) s)).card = 0 ∧
    ((range 4).filter (fun s => 4 ≤ sumRep (four : Set ℕ) s)).card = 1 := by
  simp only [sumRep_eq_twice_strictSumCount]
  decide

-- A zero cap forces every finite prefix to be empty and is impossible for a cofinite basis.
example (A : Set ℕ) (N : ℕ) (hM : ∀ s < 2 * N, sumRep A s ≤ 0) : prefixCount A N = 0 := by
  have h := prefixCount_sq_le_of_sumRep_le A 0 N hM
  simpa using h

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (hM : ∀ s, sumRep A s ≤ 0) : False := by
  obtain ⟨X, hX, hcount⟩ := frequently_atTop.mp (frequently_four_le_sumRep_count A hA 0 hM) 1
  have hempty : (range X).filter (fun s => 4 ≤ sumRep A s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hfour := (mem_filter.mp hs).2
    have hzero := hM s
    omega
  rw [hempty, card_empty, Nat.mul_zero] at hcount
  omega

#print axioms prefixCount_sq_le_of_sumRep_le
#print axioms four_le_sumRep_count_of_dense_prefix
#print axioms frequently_four_le_sumRep_count
#print axioms one_div_le_upperDensity_four_le_sumRep
