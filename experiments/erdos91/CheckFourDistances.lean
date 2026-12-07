import ErdosSwarm

/-! Root-import checks for Erdős #91 at eight and nine points: eight points determine at least
four distances, and the minimum number of distances is four for eight and for nine points. -/

open Erdos91 EuclideanGeometry

example : ∀ {A : Finset ℝ²}, 8 ≤ A.card → 4 ≤ distinctDistances A :=
  ErdosSwarm.Erdos91.four_le_distinctDistances

example : minimalDistinctDistances ℝ² 8 = 4 := ErdosSwarm.Erdos91.minimalDistinctDistances_eight

example : minimalDistinctDistances ℝ² 9 = 4 := ErdosSwarm.Erdos91.minimalDistinctDistances_nine

example : ¬ UniqueMinimizer 8 := ErdosSwarm.Results.erdos_91_variants_eight

example : ¬ UniqueMinimizer 9 := ErdosSwarm.Results.erdos_91_variants_nine

#print axioms ErdosSwarm.Erdos91.four_le_distinctDistances
#print axioms ErdosSwarm.Erdos91.minimalDistinctDistances_eight
#print axioms ErdosSwarm.Erdos91.minimalDistinctDistances_nine
#print axioms ErdosSwarm.Results.erdos_91_variants_eight
#print axioms ErdosSwarm.Results.erdos_91_variants_nine

-- The Formal Conjectures statements, through `type_of%`.
example : type_of% @Erdos91.erdos_91.variants.eight := ErdosSwarm.Results.erdos_91_variants_eight
example : type_of% @Erdos91.erdos_91.variants.nine := ErdosSwarm.Results.erdos_91_variants_nine
