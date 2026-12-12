import ErdosSwarm

/-!
# The blow-up of `C₅` needs `n²` deletions (Erdős #23, `blowupC5_tight`)

The two `example`s restate FC `ErdosProblems/23.lean:112-114` token for token, under its
`open scoped Classical in`, and prove it from the module and from the Results export.
At `n = 1` (the `5`-cycle itself) every bipartite subgraph misses an edge, so `blowupC5 1` is
not bipartite.
-/

open SimpleGraph BigOperators

namespace Erdos23

open scoped Classical in
example (n : ℕ) (_hn : 0 < n) (H : SimpleGraph (ZMod 5 × Fin n))
    (hH : H ≤ blowupC5 n) (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card :=
  ErdosSwarm.Erdos23.blowupC5_tight n _hn H hH hBip

open scoped Classical in
example (n : ℕ) (_hn : 0 < n) (H : SimpleGraph (ZMod 5 × Fin n))
    (hH : H ≤ blowupC5 n) (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card :=
  ErdosSwarm.Results.erdos_23_blowupC5_tight n _hn H hH hBip

open scoped Classical in
/-- At `n = 1`: every bipartite subgraph of `blowupC5 1` misses at least one edge. -/
example (H : SimpleGraph (ZMod 5 × Fin 1)) (hH : H ≤ blowupC5 1) (hBip : H.IsBipartite) :
    1 ≤ ((blowupC5 1).edgeFinset \ H.edgeFinset).card := by
  simpa using ErdosSwarm.Results.erdos_23_blowupC5_tight 1 one_pos H hH hBip

/-- At `n = 1`, `blowupC5 1` (a `5`-cycle) is not bipartite: otherwise it would be a bipartite
subgraph of itself missing no edge. -/
example : ¬ (blowupC5 1).IsBipartite := by
  classical
  intro h
  have := ErdosSwarm.Results.erdos_23_blowupC5_tight 1 one_pos (blowupC5 1) le_rfl h
  simp at this

open scoped Classical in
/-- At `n = 3`, the bound is `9`. -/
example (H : SimpleGraph (ZMod 5 × Fin 3)) (hH : H ≤ blowupC5 3) (hBip : H.IsBipartite) :
    9 ≤ ((blowupC5 3).edgeFinset \ H.edgeFinset).card := by
  simpa using ErdosSwarm.Results.erdos_23_blowupC5_tight 3 (by norm_num) H hH hBip

end Erdos23

/-- info: 'ErdosSwarm.Erdos23.blowupC5_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos23.blowupC5_tight

/-- info: 'ErdosSwarm.Results.erdos_23_blowupC5_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_23_blowupC5_tight

/-- info: 'ErdosSwarm.Erdos23.cycle_bound_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos23.cycle_bound_int
