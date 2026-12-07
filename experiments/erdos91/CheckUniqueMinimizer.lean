import ErdosSwarm

/-!
# Root-import checks for similarity and uniqueness in Erdős #91

The final example recovers uniqueness for three points from the classification
of optimal triangles up to similarity.
-/

open Erdos91 EuclideanGeometry

example : Equivalence DilationEquivSimilar :=
  ErdosSwarm.Erdos91.dilationEquivSimilar_equivalence

example (f : ℝ² ≃ᵈ ℝ²) (A : Finset ℝ²) :
    distinctDistances (A.map f.toEquiv.toEmbedding) = distinctDistances A :=
  ErdosSwarm.Erdos91.distinctDistances_map_dilationEquiv f A

example {A B : Finset ℝ²} {n : ℕ} (h : DilationEquivSimilar A B) (hA : IsOptimal A n) :
    IsOptimal B n :=
  ErdosSwarm.Erdos91.isOptimal_of_dilationEquivSimilar hA h

example {A : Finset ℝ²} {n : ℕ} (hA : IsOptimal A n) :
    UniqueMinimizer n ↔ ∀ B : Finset ℝ², IsOptimal B n → DilationEquivSimilar A B :=
  ErdosSwarm.Erdos91.uniqueMinimizer_iff_of_isOptimal hA

-- Apply the reverse implication with the unit equilateral triangle as the fixed minimizer.
example : UniqueMinimizer 3 := by
  apply (ErdosSwarm.Erdos91.uniqueMinimizer_iff_of_isOptimal
    erdos_91.test.equiTriangle_optimal).2
  intro B hB
  exact ErdosSwarm.Erdos91.dilationEquivSimilar_equivalence.symm
    (ErdosSwarm.Erdos91.equiTriangle_unique_optimal B hB)

#print axioms ErdosSwarm.Erdos91.dilationEquivSimilar_equivalence
#print axioms ErdosSwarm.Erdos91.distinctDistances_map_dilationEquiv
#print axioms ErdosSwarm.Erdos91.isOptimal_of_dilationEquivSimilar
#print axioms ErdosSwarm.Erdos91.uniqueMinimizer_iff_of_isOptimal
