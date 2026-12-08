import ErdosSwarm

/-! # Prefix bounds and cutoff examples for fourfold representation mass -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset

example (A : Set ℕ) (X : ℕ) : fourfoldSquareMass A X =
    ∑ s ∈ (range X).filter (fun s => 4 ≤ sumRep A s), (sumRep A s) ^ 2 := rfl

example (A : Set ℕ) {X Y : ℕ} (h : X ≤ Y) : fourfoldSquareMass A X ≤ fourfoldSquareMass A Y :=
  fourfoldSquareMass_mono A h

example (A : Set ℕ) (N : ℕ) :
    2 * (prefixCount A N) ^ 2 ≤
      4 * (N - 1) + 6 * prefixCount A N + fourfoldSquareMass A (2 * N) :=
  two_mul_prefixCount_sq_le_fourfold_square_mass A N

example (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : (3 / 2 : ℝ) * Real.sqrt N ≤ (prefixCount A N : ℝ)) :
    (N : ℝ) / 2 - 9 * Real.sqrt N ≤ (fourfoldSquareMass A (2 * N) : ℝ) :=
  half_sub_sqrt_le_fourfold_square_mass A N hN h

example (A : Set ℕ) : fourfoldSquareMass A 0 = 0 := by simp [fourfoldSquareMass]

example (A : Set ℕ) : fourfoldSquareMass A 1 = 0 := by
  classical
  have h : sumRep A 0 ≤ 1 := by
    rw [sumRep_def]
    exact (card_filter_le ..).trans (by simp)
  have hsmall : ¬ 4 ≤ sumRep A 0 := by omega
  simp [fourfoldSquareMass, hsmall, -sumRep_def]

example (A : Set ℕ) :
    2 * (prefixCount A 1) ^ 2 ≤ 6 * prefixCount A 1 + fourfoldSquareMass A 2 := by
  simpa using two_mul_prefixCount_sq_le_fourfold_square_mass A 1

private def triple : Finset ℕ := {0, 1, 2}
private def quadruple : Finset ℕ := {0, 1, 2, 3}

-- The diagonal raises the count at 2 to three, which contributes zero square mass.
example : sumRep (triple : Set ℕ) 2 = 3 ∧ fourfoldSquareMass (triple : Set ℕ) 6 = 0 := by
  unfold fourfoldSquareMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

-- The two unordered pairs at 3 give four ordered pairs and contribute 16 at cutoff 4.
example : sumRep (quadruple : Set ℕ) 3 = 4 ∧
    fourfoldSquareMass (quadruple : Set ℕ) 3 = 0 ∧
    fourfoldSquareMass (quadruple : Set ℕ) 4 = 16 ∧
    fourfoldSquareMass (quadruple : Set ℕ) 8 = 16 := by
  unfold fourfoldSquareMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

example (A : Set ℕ) (h : 150 ≤ prefixCount A 10000) : 4100 ≤ fourfoldSquareMass A 20000 := by
  have hdense : (3 / 2 : ℝ) * Real.sqrt 10000 ≤ (prefixCount A 10000 : ℝ) := by
    norm_num
    exact_mod_cast h
  have hm : (4100 : ℝ) ≤ (fourfoldSquareMass A 20000 : ℝ) := calc
    _ = (10000 : ℝ) / 2 - 9 * Real.sqrt 10000 := by norm_num
    _ ≤ _ := half_sub_sqrt_le_fourfold_square_mass A 10000 (by decide) hdense
  exact_mod_cast hm

#print axioms fourfoldSquareMass_mono
#print axioms two_mul_prefixCount_sq_le_fourfold_square_mass
#print axioms half_sub_sqrt_le_fourfold_square_mass
