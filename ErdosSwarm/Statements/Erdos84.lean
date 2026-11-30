import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

/-!
# Erdős Problem 84

*Reference:* [erdosproblems.com/84](https://www.erdosproblems.com/84)

The problem text in the docstring of `erdos_84` is quoted verbatim from erdosproblems.com/84 (as
relayed in the task thread). The problem has two parts, stated separately as
`erdos_84.parts.i` and `erdos_84.parts.ii`; `erdos_84` is their conjunction.
-/

namespace ErdosSwarm.Statements

open Filter Asymptotics

/-- The cycle set of a graph `G` on `Fin n`: the set of `ℓ` such that `G` contains a cycle of
length `ℓ`. It is automatically a subset of `{3, …, n}`, since a cycle has length at least `3`
and visits each of its at most `n` vertices once. -/
def erdos84CycleSet {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ := G.cycleLengths

/-- `erdos84F n` is the number of sets `A ⊆ {3, …, n}` that are the cycle set of some graph on
`n` vertices. (It is finite: every such set is a subset of `{3, …, n}`.) -/
noncomputable def erdos84F (n : ℕ) : ℕ :=
  Set.ncard {A : Set ℕ | ∃ G : SimpleGraph (Fin n), erdos84CycleSet G = A}

/-- First part of Erdős #84: $f(n) = o(2^n)$. -/
def erdos_84.parts.i : Prop :=
  (fun n : ℕ ↦ (erdos84F n : ℝ)) =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n)

/-- Second part of Erdős #84: $f(n) / 2^{n/2} \to \infty$. -/
def erdos_84.parts.ii : Prop :=
  Tendsto (fun n : ℕ ↦ (erdos84F n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)) atTop atTop

/--
The cycle set of a graph $G$ on $n$ vertices is a set $A\subseteq \{3,\ldots,n\}$ such that
there is a cycle in $G$ of length $\ell$ if and only if $\ell \in A$. Let $f(n)$ count the number
of possible such $A$. Prove that $f(n)=o(2^n)$. Prove that $f(n)/2^{n/2}\to \infty$.

Here "graph" is a simple graph, the vertex set is `Fin n`, a cycle of length `ℓ` is a closed walk
`w` with `w.IsCycle` and `w.length = ℓ` (Mathlib cycles have length `≥ 3`), and `2^{n/2}` is the
real power `2 ^ (n / 2 : ℝ)`. The empty set (cycle set of a forest) counts, so `f(n) ≥ 1`.
"Possible" is read as: `A` is the cycle set of at least one graph on `n` vertices.
-/
def erdos_84 : Prop := erdos_84.parts.i ∧ erdos_84.parts.ii

end ErdosSwarm.Statements
