import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Defs

namespace ErdosSwarm.Statements

universe u

/-- Every `n + 1` distinct elements of `G` contain a commuting pair. -/
def erdos117_groupCondition (G : Type u) [Group G] (n : ℕ) : Prop :=
  ∀ s : Finset G, n < s.card → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x * y = y * x

/-- All groups satisfying the commuting-pair condition admit a cover by at most
`k` abelian subgroups. -/
def erdos117_uniformBound (n k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], erdos117_groupCondition G n →
    ∃ m ≤ k, ∃ H : Fin m → Subgroup G,
      (∀ i x y, x ∈ H i → y ∈ H i → x * y = y * x) ∧
      ∀ x : G, ∃ i, x ∈ H i

/--
[Erdős Problem #117](https://www.erdosproblems.com/117) asks:
"Estimate $h(n)$ as well as possible."

Here $h(n)$ is the least uniform bound on the number of abelian subgroups needed
to cover a group in which every subset of more than $n$ elements has two distinct
commuting elements. Finite subsets suffice because any subset with more than $n$
elements contains $n+1$ distinct elements.

The parameter `h` represents a proposed answer function. The proposition specifies
its exact values, which can also be used to formulate estimates.
-/
def erdos_117 (h : ℕ → ℕ) : Prop :=
  ∀ n, IsLeast {k | erdos117_uniformBound.{u} n k} (h n)

end ErdosSwarm.Statements
