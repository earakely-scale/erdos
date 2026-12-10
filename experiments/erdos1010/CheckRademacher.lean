import ErdosSwarm

/-!
# Check: Erdős #1010, `erdos_1010.variants.rademacher`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1010/CheckRademacher.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1010.erdos_1010.variants.rademacher :=
  ErdosSwarm.Results.erdos_1010_variants_rademacher

-- The same statement, written out token for token as in FC 1010.lean.
section Literal

open SimpleGraph

namespace Erdos1010

open scoped Classical in
example : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + 1 → n / 2 ≤ (G.cliqueFinset 3).card :=
  ErdosSwarm.Results.erdos_1010_variants_rademacher

end Erdos1010

end Literal

section Cases

open ErdosSwarm.Erdos1010

-- `n = 4`: five edges (`K₄` minus an edge) force two triangles.
open scoped Classical in
example (G : SimpleGraph (Fin 4)) (h : G.edgeFinset.card = 5) : 2 ≤ (G.cliqueFinset 3).card :=
  rademacher_fin 4 G h

-- `n = 7`: `⌊49/4⌋ + 1 = 13` edges force three triangles.
open scoped Classical in
example (G : SimpleGraph (Fin 7)) (h : G.edgeFinset.card = 13) : 3 ≤ (G.cliqueFinset 3).card :=
  rademacher_fin 7 G h

-- Mantel inside a vertex set: a triangle-free set spans at most `⌊|s|²/4⌋` edges.
example {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (h : tri G s = ∅) : E G s ≤ 2 * (s.card ^ 2 / 4) :=
  mantel G s h

-- The vertex-set form at any size.
example {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (h : 2 * (s.card ^ 2 / 4 + 1) ≤ E G s) : s.card / 2 ≤ (tri G s).card :=
  rademacher G s h

end Cases

/-- info: 'ErdosSwarm.Results.erdos_1010_variants_rademacher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1010_variants_rademacher
