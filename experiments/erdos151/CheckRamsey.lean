import ErdosSwarm

/-!
# The triangle-free Ramsey threshold at small orders
-/

open SimpleGraph
open _root_.Erdos151 (H)
open ErdosSwarm.Erdos151

example (n t : ℕ) : classicalRamsey 3 t ≤ n ↔ t ≤ H n :=
  classicalRamsey_three_le_iff n t

example (n : ℕ) : ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.indepNum = H n :=
  exists_triangleFree_indepNum_eq_H n

example (n : ℕ) (hn : 2 ≤ n) : ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ G.indepNum = H n ∧ G.cliqueNum = 2 ∧
      n ≤ G.chromaticNumber.toNat * H n :=
  exists_cliqueNum_two_indepNum_eq_H hn

example : H 0 = 0 := by
  obtain ⟨G, _, hα⟩ := exists_triangleFree_indepNum_eq_H 0
  rw [← hα, indepNum_of_isEmpty]

example : H 1 = 1 := by
  obtain ⟨G, _, hα⟩ := exists_triangleFree_indepNum_eq_H 1
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hlo : 0 < G.indepNum := indepNum_pos
  have hhi : G.indepNum ≤ 1 := by
    simpa only [hs.card_eq, Fintype.card_fin] using s.card_le_univ
  omega

private theorem H_two : H 2 = 1 := by
  obtain ⟨G, _, hα⟩ := exists_triangleFree_indepNum_eq_H 2
  have hlo : 0 < G.indepNum := indepNum_pos
  have hhi := H_lt_of_two_le (n := 2) le_rfl
  omega

example : classicalRamsey 3 2 = 3 := by
  apply le_antisymm
  · refine (ErdosSwarm.Erdos627.classicalRamsey_le_iff 3 2 3).2 fun G => ?_
    by_cases hω : 3 ≤ G.cliqueNum
    · exact Or.inl hω
    · exact Or.inr (ErdosSwarm.Erdos627.indepNum_ge_of_cliqueNum_le G (k := 2) (t := 1)
        (by omega) (by decide))
  · have h : ¬ classicalRamsey 3 2 ≤ 2 := by
      rw [classicalRamsey_three_le_iff, H_two]
      decide
    omega

/-- info: 'ErdosSwarm.Erdos151.H_le_indepNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms H_le_indepNum

/-- info: 'ErdosSwarm.Erdos151.classicalRamsey_three_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classicalRamsey_three_le_iff

/-- info: 'ErdosSwarm.Erdos151.exists_triangleFree_indepNum_eq_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_triangleFree_indepNum_eq_H

/-- info: 'ErdosSwarm.Erdos151.H_lt_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms H_lt_of_two_le

/-- info: 'ErdosSwarm.Erdos151.exists_cliqueNum_two_indepNum_eq_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_cliqueNum_two_indepNum_eq_H
