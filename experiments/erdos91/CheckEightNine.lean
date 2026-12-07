import ErdosSwarm

/-! Root-import checks for the non-similar four-distance sets of eight and nine points. -/

open Erdos91 EuclideanGeometry

-- The two displayed statements of the task, verbatim.
example : ∃ A B : Finset ℝ², A.card = 8 ∧ B.card = 8 ∧ distinctDistances A = 4 ∧
    distinctDistances B = 4 ∧ ¬ Erdos91.DilationEquivSimilar A B :=
  ErdosSwarm.Erdos91.exists_dissimilar_eight

example : ∃ A B : Finset ℝ², A.card = 9 ∧ B.card = 9 ∧ distinctDistances A = 4 ∧
    distinctDistances B = 4 ∧ ¬ Erdos91.DilationEquivSimilar A B :=
  ErdosSwarm.Erdos91.exists_dissimilar_nine

#print axioms ErdosSwarm.Erdos91.exists_dissimilar_eight
#print axioms ErdosSwarm.Erdos91.exists_dissimilar_nine
