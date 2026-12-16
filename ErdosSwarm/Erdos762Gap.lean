import ErdosSwarm.Erdos762

/-!
# The chromatic gap in the Erdős #762 counterexample

`ErdosSwarm.Erdos762` proves that the 19-vertex graph has chromatic number 7 and
cochromatic number 4 under every relabelling of its vertices.
-/

namespace ErdosSwarm.Erdos762Gap

open SimpleGraph

/-- The 19-vertex graph of `Erdos762` has `χ = ζ + 3`. -/
theorem chromaticNumber_eq_cochromaticNumber_add_three {V : Type*} [Finite V] (e : V ≃ Fin 19) :
    (Erdos762.G.comap e).chromaticNumber =
      (Erdos762.G.comap e).cochromaticNumber + 3 := by
  rw [Erdos762.chromaticNumber_eq e, Erdos762.cochromaticNumber_eq e]
  rfl

end ErdosSwarm.Erdos762Gap
