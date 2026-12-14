import ErdosSwarm

/-! Check `f 3 = 6`, `11 ≤ f 5` and the reduction of FC's small values of Erdős #21 to
`13 ≤ f 5` through the root import. -/

example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 3 F) : 6 ≤ F.card :=
  ErdosSwarm.Erdos21.six_le_card F hF

example : 6 ≤ Erdos21.f 3 := ErdosSwarm.Erdos21.six_le_f_three

example : Erdos21.f 3 = 6 := ErdosSwarm.Erdos21.f_three

example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 5 F) : 11 ≤ F.card :=
  ErdosSwarm.Erdos21.eleven_le_card F hF

example : 11 ≤ Erdos21.f 5 := ErdosSwarm.Erdos21.eleven_le_f_five

/-- No family of at most five members is an Erdős–Lovász family of order three. -/
example (F : Finset (Finset ℕ)) (hcard : F.card ≤ 5) : ¬ Erdos21.IsErdosLovaszFamily 3 F :=
  fun hF => by have := ErdosSwarm.Erdos21.six_le_card F hF; omega

/-- The FC statement, written out, is the left side of `small_values_iff`. -/
example : type_of% @Erdos21.erdos_21.variants.small_values =
    (Erdos21.f 1 = 1 ∧ Erdos21.f 2 = 3 ∧ Erdos21.f 3 = 6 ∧ Erdos21.f 4 = 9 ∧
      Erdos21.f 5 = 13) := rfl

example : type_of% @Erdos21.erdos_21.variants.small_values ↔ 13 ≤ Erdos21.f 5 :=
  ErdosSwarm.Erdos21.small_values_iff

#print axioms ErdosSwarm.Erdos21.six_le_card
#print axioms ErdosSwarm.Erdos21.six_le_f_three
#print axioms ErdosSwarm.Erdos21.f_three
#print axioms ErdosSwarm.Erdos21.eleven_le_card
#print axioms ErdosSwarm.Erdos21.eleven_le_f_five
#print axioms ErdosSwarm.Erdos21.small_values_iff
