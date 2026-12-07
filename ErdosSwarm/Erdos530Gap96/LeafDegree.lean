import ErdosSwarm.Erdos530Gap.RefinementCounts
import ErdosSwarm.Erdos530Gap96.Data

/-!
# Terminal degrees at level `2^46` for the 24/25 bound in Erdős #530

Brief B3 of `Erdos530Gap96/PLAN.md` (`experiments/erdos530/upper-deletion-sharper/NOTES.md`
§2 ¶1): in the terminal graph of the five-rule refinement, every live vertex has at most
`level96 = 2^46` live neighbours.

The run stops with `query = none` (`follow_terminal_bounds`), so its first rule bounds the
number of stored edges through each vertex by the level (`edge_degree_of_query_eq_none`).
Distinct neighbours `y` of `x` give distinct stored edges `{y, x}`. The census
`Erdos530Gap103.leaf_census` uses the same argument, but exports only the total count of
adjacent pairs, so the per-vertex bound is stated here.

Status: Lean-checked, unconditional.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting

open scoped Classical in
/-- If at most `l` stored edges contain each vertex, then each live vertex has at most `l`
live neighbours in the leaf graph. -/
theorem live_degree_le_of_bounded (s : State) {l : ℕ} (he : Bounded s.edges 1 l) (x : ℕ) :
    (s.live.filter (s.leaf.graph.Adj x)).card ≤ l := by
  apply le_trans _ (he {x} (card_singleton x))
  apply card_le_card_of_injOn (fun y => {y, x})
  · intro y hy
    have hxy : s.leaf.graph.Adj x y := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨by simpa only [pair_comm y x] using hxy.2, by simp⟩
  · intro y hy z _ heq
    have hxy : s.leaf.graph.Adj x y := (mem_filter.mp hy).2
    exact (insert_inj (notMem_singleton.mpr hxy.1.symm)).mp heq

open scoped Classical in
/-- **B3.** Terminal degrees are at most the level (`edge_degree_of_query_eq_none` on the state
of `follow_terminal_bounds`; the census `leaf_census` exports only the total). -/
theorem leaf_degree96 (C I : Finset ℕ) :
    let s := (follow C level96 I).1
    ∀ v ∈ s.live, (s.live.filter (s.leaf.graph.Adj v)).card ≤ level96 := by
  intro s v _
  obtain ⟨hs, -, stop, -⟩ := follow_terminal_bounds C I level96 (by norm_num [level96])
  exact live_degree_le_of_bounded s (edge_degree_of_query_eq_none hs stop) v

end ErdosSwarm.Erdos530Gap96
