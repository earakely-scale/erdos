import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat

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
[Erdős Problem #117](https://www.erdosproblems.com/117) asks for the best
possible estimate of $h(n)$, the least uniform bound on the number of abelian
subgroups needed to cover a group in which every set of more than $n$ elements
contains two distinct commuting elements.
-/
noncomputable def erdos117H (n : ℕ) : ℕ :=
  sInf {k | erdos117_uniformBound.{u} n k}

/--
Pyber [Py87] proved that there are real constants $1 < c_1 < c_2$ such that
$c_1^n < h(n) < c_2^n$ for all sufficiently large $n$.
-/
def erdos_117_pyber_bounds : Prop :=
  ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ c₁ < c₂ ∧
    ∀ᶠ n in Filter.atTop, c₁ ^ n < (erdos117H.{u} n : ℝ) ∧ (erdos117H.{u} n : ℝ) < c₂ ^ n

end ErdosSwarm.Statements
