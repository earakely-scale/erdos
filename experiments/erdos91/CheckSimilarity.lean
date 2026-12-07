import ErdosSwarm

/-!
Root-import checks for `ErdosSwarm/Erdos91Similarity.lean` (task t-02fa3739b8).
Run after `lake build`: `lake env lean experiments/erdos91/CheckSimilarity.lean`.
-/

open Erdos91 EuclideanGeometry

-- The three exact displayed statements.
example {A B : Finset ℝ²} (h : Erdos91.DilationEquivSimilar A B) : B.card = A.card :=
  ErdosSwarm.Erdos91.card_eq_of_dilationEquivSimilar h

example {A B : Finset ℝ²} (h : Erdos91.DilationEquivSimilar A B) :
    distinctDistances B = distinctDistances A :=
  ErdosSwarm.Erdos91.distinctDistances_eq_of_dilationEquivSimilar h

example {A B : Finset ℝ²} {n : ℕ} (hA : Erdos91.IsOptimal A n)
    (h : Erdos91.DilationEquivSimilar A B) : Erdos91.IsOptimal B n :=
  ErdosSwarm.Erdos91.isOptimal_of_dilationEquivSimilar hA h

/-- `x ↦ 2 • x` is a dilation equivalence of the plane taking the unit square onto its double. -/
lemma unitSquare_similar_double :
    Erdos91.DilationEquivSimilar Erdos91.unitSquare
      (Erdos91.unitSquare.image (fun x : ℝ² => (2 : ℝ) • x)) := by
  refine ⟨DilationEquiv.smulTorsor (0 : ℝ²) (two_ne_zero : (2 : ℝ) ≠ 0), ?_⟩
  rw [Finset.coe_image]
  congr 1
  funext x
  simp [DilationEquiv.smulTorsor_apply]

-- The doubled unit square is optimal, from the accepted `unitSquare_optimal` through the new theorem.
example : Erdos91.IsOptimal (Erdos91.unitSquare.image (fun x : ℝ² => (2 : ℝ) • x)) 4 :=
  ErdosSwarm.Erdos91.isOptimal_of_dilationEquivSimilar ErdosSwarm.Erdos91.unitSquare_optimal
    unitSquare_similar_double

#print axioms ErdosSwarm.Erdos91.map_eq_of_dilationEquiv_image_eq
#print axioms ErdosSwarm.Erdos91.distanceSet_map_dilationEquiv
#print axioms ErdosSwarm.Erdos91.distinctDistances_map_dilationEquiv
#print axioms ErdosSwarm.Erdos91.card_eq_of_dilationEquivSimilar
#print axioms ErdosSwarm.Erdos91.distinctDistances_eq_of_dilationEquivSimilar
#print axioms ErdosSwarm.Erdos91.isOptimal_of_dilationEquivSimilar
#print axioms unitSquare_similar_double
