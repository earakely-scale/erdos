import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.SetTheory.Cardinal.Aleph

namespace ErdosSwarm.Statements

open scoped Cardinal

universe u

/-- Erdős Problem 62 asks for a graph “whose chromatic number is $4$ (or even $\aleph_0$)
which is a subgraph of both” given graphs of chromatic number $\aleph_1$.
This is the chromatic number four question. See https://www.erdosproblems.com/62. -/
def erdos_62 : Prop :=
  ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    G₁.chromaticCardinal = ℵ₁ → G₂.chromaticCardinal = ℵ₁ →
      ∃ (V : Type u) (G : SimpleGraph V),
        G.chromaticCardinal = 4 ∧ G.IsContained G₁ ∧ G.IsContained G₂

/-- The stronger question from Erdős Problem 62 asks for a common subgraph of chromatic
number $\aleph_0$. See https://www.erdosproblems.com/62. -/
def erdos_62_countable : Prop :=
  ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    G₁.chromaticCardinal = ℵ₁ → G₂.chromaticCardinal = ℵ₁ →
      ∃ (V : Type u) (G : SimpleGraph V),
        G.chromaticCardinal = ℵ₀ ∧ G.IsContained G₁ ∧ G.IsContained G₂

end ErdosSwarm.Statements
