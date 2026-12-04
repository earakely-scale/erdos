import ErdosSwarm.Erdos530Gap78.Main78

/-!
# Former proof plan for the 77/78 upper bound in Erdős #530

Every lemma of the plan is proved, and the unconditional theorem
`visible_gap_78 : ∀ N, 2 ^ 720 ≤ N → ℓ(N) < (77/78)·√N` is in `Main78.lean`, which the library
root imports (as is the stage-1 bound `visible_gap_89` of `Main89.lean`). `PLAN.md` maps
each brief to its module. The plan's names remain available, with their statements
unchanged, for checks that import this module.

Three wiring declarations of the plan have no copy, because the proved modules state the
same thing without the `Inputs` structure:

* `visible_gap_89_of_inputs` is `visible_gap_89_of_cover` (`Host.lean`) applied to
  `cover_7_of_inputs`; `visible_gap_89` (`Main89.lean`) is that with `coverInputs`.
* `visible_gap_78_of_inputs`, `Inputs` and `inputs` are `visible_gap_78_of_parts`
  (`Assembly.lean`) applied to the theorems listed in the header of `Main78.lean`.
* `window_transfer` is `windowTransfer_holds` (`WindowTransfer.lean`).
-/

namespace ErdosSwarm.Erdos530Gap78.Plan

export ErdosSwarm.Erdos530Gap78
  (second_occurrence missing_energy rounding grid_lower seed_lower CoverInputs coverInputs
   few_outsiders_of_inputs cover_7_of_inputs visible_gap_89_of_cover visible_gap_89
   indep_tail refined_count refined_leaf windowTransfer_holds graph_size_96 pair_tail_78
   visible_gap_78_of_parts visible_gap_78)

end ErdosSwarm.Erdos530Gap78.Plan
