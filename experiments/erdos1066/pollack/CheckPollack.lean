import ErdosSwarm

/-! # Root-import checks for Pollack's bound and the lexicographic deletion argument -/

open ErdosSwarm.Erdos1066
open SimpleGraph (UnitDistancePlaneGraph)
open scoped EuclideanGeometry

example : type_of% @_root_.Erdos1066.erdos_1066.variants.pollack :=
  ErdosSwarm.Results.erdos_1066_variants_pollack

example (n : ℕ) : (n : ℝ) / 4 ≤ (_root_.Erdos1066.g n : ℝ) :=
  ErdosSwarm.Results.erdos_1066_variants_pollack n

open scoped Classical in
example (X : Finset ℝ²) (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) (p : ℝ²) :
    (X.filter (fun q ↦ toLex (q 0, q 1) < toLex (p 0, p 1) ∧ dist q p = 1)).card ≤ 3 := by
  refine (Finset.card_le_card ?_).trans (card_lex_unit_neighbours_le_three X hX p)
  intro q hq
  obtain ⟨hqX, hlex, hd⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqX, hlex.le, hd⟩

example (X : Finset ℝ²) (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) :
    ∃ I ⊆ X, X.card ≤ 4 * I.card ∧ (I : Set ℝ²).Pairwise (fun x y ↦ 1 < dist x y) :=
  exists_large_separated_subset X hX

example (X : Finset ℝ²) (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) :
    X.card ≤ 4 * (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum :=
  card_le_four_mul_indepNum X hX

example : _root_.Erdos1066.g 0 = 0 := by
  have h := _root_.Erdos1066.g_le (∅ : Finset ℝ²) (by simp)
  simpa using h

example : 2 ≤ _root_.Erdos1066.g 5 := by
  have h := ErdosSwarm.Results.erdos_1066_variants_pollack 5
  by_contra! hsmall
  have hu : (_root_.Erdos1066.g 5 : ℝ) ≤ 1 := by
    exact_mod_cast (by omega : _root_.Erdos1066.g 5 ≤ 1)
  linarith

#print axioms ErdosSwarm.Erdos1066.card_lex_unit_neighbours_le_three
#print axioms ErdosSwarm.Erdos1066.exists_large_separated_subset
#print axioms ErdosSwarm.Erdos1066.card_le_four_mul_indepNum
#print axioms ErdosSwarm.Erdos1066.pollack
#print axioms ErdosSwarm.Results.erdos_1066_variants_pollack
