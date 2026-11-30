import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 112

* [Problem statement and bounds](https://www.erdosproblems.com/latex/112)
* [Erdős and Rado, *Partition relations and transitivity domains of binary relations*
  (1967)](https://users.renyi.hu/~p_erdos/1967-19.pdf)
-/

namespace ErdosSwarm.Statements

/-- On `k` vertices, every loopless directed graph has an independent set of size `n`
or a transitive tournament of size `m`. Opposite arcs are allowed. The tournament
embedding takes a subgraph with all forward arcs in the indicated order. Deleting
one arc from each opposite pair preserves independence and gives an oriented graph
whose transitive tournaments are also subgraphs of the original. -/
def erdos112Property (n m k : ℕ) : Prop :=
  ∀ arc : Fin k → Fin k → Prop,
    (∀ u, ¬ arc u u) →
      (∃ e : Fin n ↪ Fin k, ∀ i j, ¬ arc (e i) (e j)) ∨
      (∃ e : Fin m ↪ Fin k, ∀ i j, i < j → arc (e i) (e j))

/-- The threshold for Erdős Problem 112, given by the infimum of the vertex counts
that force either configuration. -/
noncomputable def erdos_112.answer (n m : ℕ) : ℕ :=
  sInf {k | erdos112Property n m k}

/--
Erdős Problem 112 asks to “Determine $k(n,m)$,” the least number of vertices that forces
“either an independent set of size $n$ or a transitive tournament of size $m$”
in every directed graph.

Exact sizes are encoded by embeddings
from `Fin n` and `Fin m`. When either size is zero, the corresponding empty embedding
is available even on zero vertices, so the least threshold is zero.
-/
def erdos_112 : Prop :=
  ∀ n m, IsLeast {v | erdos112Property n m v} (erdos_112.answer n m)

/-- The known general upper bound quoted on the problem page, due to Erdős and Rado.
For $n \ge 2$ and $m \ge 1$, $k(n,m) \le (2^{m-1}(n-1)^m+n-2)/(2n-3)$.
The quotient is an integer under these hypotheses. -/
def erdos112ErdosRadoUpperBound : Prop :=
  ∀ n m, 2 ≤ n → 1 ≤ m →
    erdos_112.answer n m ≤ (2 ^ (m - 1) * (n - 1) ^ m + (n - 2)) / (2 * n - 3)

/-- The known upper bound $k(n,3) \le n^2$ attributed to Larson and Mitchell on the
problem page. -/
def erdos112TransitiveTriangleUpperBound : Prop :=
  ∀ n, erdos_112.answer n 3 ≤ n ^ 2

/-- The known exponential upper bound quoted on the problem page, obtained from
Zach Hunter's comparison with three-colour Ramsey numbers. -/
def erdos112ExponentialUpperBound : Prop :=
  ∀ n m, erdos_112.answer n m ≤ 3 ^ (n + 2 * m)

end ErdosSwarm.Statements
