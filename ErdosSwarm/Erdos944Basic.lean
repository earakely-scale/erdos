import FormalConjectures.ErdosProblems.«944»

/-!
# Critical edges in Erdős problem 944
-/

namespace ErdosSwarm.Erdos944

universe u

/-- A finite graph satisfies the Erdős 944 condition at `r = 1` exactly when it is
`k`-critical and has no critical edge. Finiteness matters because an infinite critical
edge set would have `ncard = 0` and would violate the condition. -/
theorem isErdos944_one_iff {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    _root_.Erdos944.SimpleGraph.IsErdos944 G k 1 ↔
      G.IsCritical k ∧ ∀ e : Sym2 V, ¬ G.IsCriticalEdge e := by
  constructor
  · rintro ⟨hk, hsize⟩
    refine ⟨hk, fun e he ↦ ?_⟩
    simpa using hsize {e} he
  · rintro ⟨hk, hsingle⟩
    refine ⟨hk, fun edges hcrit ↦ lt_of_not_ge (fun hsmall ↦ ?_)⟩
    rcases (Set.ncard_le_one_iff_eq (Set.toFinite edges)).mp hsmall with rfl | ⟨e, rfl⟩
    · simp [SimpleGraph.IsCriticalEdges] at hcrit
    · exact hsingle e hcrit

end ErdosSwarm.Erdos944
