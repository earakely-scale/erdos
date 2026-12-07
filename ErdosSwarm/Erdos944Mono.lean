import FormalConjectures.ErdosProblems.«944»

/-! # Monotonicity of the critical-edge bound in Erdős #944 -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- A graph witnessing the critical-edge bound at `r` witnesses every smaller bound. -/
theorem isErdos944_mono {V : Type u} {G : SimpleGraph V} {k r r' : ℕ}
    (h : G.IsErdos944 k r) (hr : r' ≤ r) : G.IsErdos944 k r' :=
  ⟨h.1, fun edges he => lt_of_le_of_lt hr (h.2 edges he)⟩

/-- Existence of an Erdős #944 witness is downward closed in the critical-edge bound. -/
theorem exists_isErdos944_of_le {k r r' : ℕ} (hr : r' ≤ r)
    (h : ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r' := by
  obtain ⟨V, G, hG⟩ := h
  exact ⟨V, G, isErdos944_mono hG hr⟩

end ErdosSwarm.Erdos944
