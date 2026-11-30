import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.SetTheory.Cardinal.Aleph

namespace ErdosSwarm.Statements

open scoped Cardinal

universe u

/-- A graph has chromatic cardinality `c` if `c` is the least cardinality of a color type
admitting a proper coloring. -/
private def hasChromaticCardinal {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) : Prop :=
  IsLeast {d | ∃ α : Type u, Cardinal.mk α = d ∧ Nonempty (G.Coloring α)} c

/-- Two graphs of chromatic cardinality ℵ₁ have a common subgraph of chromatic cardinality `c`.
An injective graph homomorphism witnesses a subgraph, allowing extra edges in the host graph. -/
private def commonSubgraphOfChromaticCardinal (c : Cardinal.{u}) : Prop :=
  ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    hasChromaticCardinal G₁ ℵ₁ → hasChromaticCardinal G₂ ℵ₁ →
      ∃ (V : Type u) (G : SimpleGraph V),
        hasChromaticCardinal G c ∧
          (∃ f : G →g G₁, Function.Injective f) ∧
          (∃ f : G →g G₂, Function.Injective f)

/-- Erdős Problem 62 asks for a graph “whose chromatic number is $4$ (or even $\aleph_0$)
which is a subgraph of both” given graphs of chromatic number $\aleph_1$.
This is the chromatic number four question. See https://www.erdosproblems.com/62. -/
def erdos_62 : Prop :=
  commonSubgraphOfChromaticCardinal.{u} 4

/-- The stronger question from Erdős Problem 62 asks for a common subgraph of chromatic
number $\aleph_0$. See https://www.erdosproblems.com/62. -/
def erdos_62_countable : Prop :=
  commonSubgraphOfChromaticCardinal.{u} ℵ₀

end ErdosSwarm.Statements
