import ErdosSwarm

/-! Dissimilar optimal one-point erasures on a one-step plateau of the #91 minimum. -/

open EuclideanGeometry Erdos91 ErdosSwarm.Erdos91

/-- The universal statement: representatives `P` with `|A| ≤ (2 g(n) + 1) |P|`. -/
example {n : ℕ} (hn : 2 ≤ n) {A : Finset ℝ²} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n) :
    ∃ P ⊆ A, (∀ p ∈ P, IsOptimal (A.erase p) n) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ DilationEquivSimilar (A.erase p) (A.erase q)) ∧
      A.card ≤ (2 * minimalDistinctDistances ℝ² n + 1) * P.card :=
  exists_dissimilar_erasures_of_plateau hn hA hflat

/-- `P` is nonempty: `|A| = n + 1 ≥ 3` forces `|P| ≥ 1`. -/
example {n : ℕ} (hn : 2 ≤ n) {A : Finset ℝ²} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n) :
    ∃ P ⊆ A, 1 ≤ P.card ∧ ∀ p ∈ P, IsOptimal (A.erase p) n := by
  obtain ⟨P, hPA, hopt, -, hcard⟩ := exists_dissimilar_erasures_of_plateau hn hA hflat
  refine ⟨P, hPA, Nat.pos_of_ne_zero fun h => ?_, hopt⟩
  rw [h, mul_zero, hA.1] at hcard
  omega

/-- The numerical corollary for general `t`. -/
example {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) {A : Finset ℝ²} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n)
    (hsmall : (t - 1) * (2 * minimalDistinctDistances ℝ² n + 1) < n + 1) :
    ∃ P ⊆ A, t ≤ P.card ∧ (∀ p ∈ P, IsOptimal (A.erase p) n) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ DilationEquivSimilar (A.erase p) (A.erase q) :=
  many_dissimilar_erasures_of_plateau hn ht hA hflat hsmall

/-- The `t = 2` threshold `2 g(n) < n`: two distinct points with optimal, non-similar
erasures. -/
example {n : ℕ} (hn : 2 ≤ n) {A : Finset ℝ²} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n)
    (hsmall : 2 * minimalDistinctDistances ℝ² n < n) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ IsOptimal (A.erase p) n ∧ IsOptimal (A.erase q) n ∧
      ¬ DilationEquivSimilar (A.erase p) (A.erase q) := by
  obtain ⟨P, hPA, hP, hopt, hdis⟩ := many_dissimilar_erasures_of_plateau
    (t := 2) hn (by norm_num) hA hflat (by omega)
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp hP
  exact ⟨p, hPA hp, q, hPA hq, hpq, hopt p hp, hopt q hq, hdis p hp q hq hpq⟩

/-- `t = 1` needs no hypothesis beyond `0 < n + 1`. -/
example {n : ℕ} (hn : 2 ≤ n) {A : Finset ℝ²} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n) :
    ∃ P ⊆ A, 1 ≤ P.card ∧ (∀ p ∈ P, IsOptimal (A.erase p) n) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ DilationEquivSimilar (A.erase p) (A.erase q) :=
  many_dissimilar_erasures_of_plateau hn le_rfl hA hflat (by simp)

/-- info: 'ErdosSwarm.Erdos91.exists_dissimilar_erasures_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_dissimilar_erasures_of_plateau

/-- info: 'ErdosSwarm.Erdos91.many_dissimilar_erasures_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms many_dissimilar_erasures_of_plateau
