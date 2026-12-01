import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

/-!
# Erdős Problem 129

* [Problem statement](https://www.erdosproblems.com/129)
* [Erdős, *Some old and new problems in various branches of combinatorics* (1997),
  Problem 2](https://doi.org/10.1016/S0012-365X(96)00173-2)
-/

namespace ErdosSwarm.Statements

/-- Every $r$-colouring of the edges of $K_N$ has an $n$-vertex set in which some
colour contains no copy of $K_k$. Each edge is an unordered pair of distinct vertices. -/
def erdos129Forces (n k r N : ℕ) : Prop :=
  ∀ colour : {e : Sym2 (Fin N) // ¬ e.IsDiag} → Fin r,
    ∃ vertices : Finset (Fin N), vertices.card = n ∧
      ∃ c : Fin r, ∀ clique : Finset (Fin N), clique ⊆ vertices → clique.card = k →
        ∃ u ∈ clique, ∃ v ∈ clique, ∃ huv : u ≠ v,
          colour ⟨s(u, v), fun h => huv (Sym2.mk_isDiag_iff.mp h)⟩ ≠ c

/-- The relation $N = R(n;k,r)$, where $R(n;k,r)$ is the least order of a complete
graph with the forcing property. -/
def erdos129Threshold (n k r N : ℕ) : Prop :=
  IsLeast {m | erdos129Forces n k r m} N

/-- Erdős Problem 129 asks to prove that “there is a constant $C=C(r)>1$ such that”
$R(n;3,r) < C^{\sqrt n}$.

The bound is stated for positive $n$ and at least two colours. With one colour,
every vertex set of size at least three in a complete graph contains a triangle
in that colour. -/
def erdos_129 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 1 < C ∧
    ∀ n : ℕ, 0 < n → ∃ N : ℕ, erdos129Threshold n 3 r N ∧ (N : ℝ) < C ^ Real.sqrt n

end ErdosSwarm.Statements
