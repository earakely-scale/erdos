import ErdosSwarm

/-!
# The first two entries of each table in Erdős #1182

The examples check the extrema against their defining sets in Formal Conjectures.
-/

open ErdosSwarm.Erdos1182.SmallValues

example :
    sInf {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ (⊤ : SimpleGraph (Fin 3)).IsContained Cᶜ}
      ≠ 2 * 3 - 1 :=
  not_isTriangleGood_top

example :
    sSup {q : ℕ | q ≤ (2 : ℕ).choose 2 ∧
      ∀ G : SimpleGraph (Fin 2), G.Connected → G.edgeSet.ncard ≤ q → Erdos1182.IsTriangleGood G}
      = 1 :=
  F_two

example :
    sSup {q : ℕ | q ≤ (3 : ℕ).choose 2 ∧
      ∀ G : SimpleGraph (Fin 3), G.Connected → G.edgeSet.ncard ≤ q → Erdos1182.IsTriangleGood G}
      = 2 :=
  F_three

example :
    sSup {q : ℕ | ∃ G : SimpleGraph (Fin 2),
      G.Connected ∧ G.edgeSet.ncard = q ∧ Erdos1182.IsTriangleGood G} = 1 :=
  f_two

example :
    sSup {q : ℕ | ∃ G : SimpleGraph (Fin 3),
      G.Connected ∧ G.edgeSet.ncard = q ∧ Erdos1182.IsTriangleGood G} = 2 :=
  f_three

example : (Erdos1182.F 2 = 1 ∧ Erdos1182.F 3 = 2) ∧
    (Erdos1182.f 2 = 1 ∧ Erdos1182.f 3 = 2) :=
  ⟨⟨F_two, F_three⟩, f_two, f_three⟩

/-- info: 'ErdosSwarm.Erdos1182.SmallValues.not_isTriangleGood_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1182.SmallValues.not_isTriangleGood_top

/-- info: 'ErdosSwarm.Erdos1182.SmallValues.F_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1182.SmallValues.F_two

/-- info: 'ErdosSwarm.Erdos1182.SmallValues.F_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1182.SmallValues.F_three

/-- info: 'ErdosSwarm.Erdos1182.SmallValues.f_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1182.SmallValues.f_two

/-- info: 'ErdosSwarm.Erdos1182.SmallValues.f_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1182.SmallValues.f_three
