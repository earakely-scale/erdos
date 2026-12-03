import ErdosSwarm.Erdos530Gap.Main

/-!
# Former proof plan for the finite Sidon bound

The conditional argument is in `Assembly.lean` and the unconditional theorem is in
`Main.lean`. The original names remain available for checks that import this module.
-/

namespace ErdosSwarm.Erdos530Gap.Plan

export ErdosSwarm.Erdos530Gap
  (signed_collision_le window_comparison row_margin WindowBounds card_lt_of_collision
   exceptional_card_lt exists_fingerprint_of_few_exceptions fingerprint_count covering96
   refinement_path refinement_accounting RefinementBounds graph_refinement leaf_indepNum_le
   exists_deletion_kernel bernoulli_card_hoeffding Inputs finite_union_bound container_tail
   host_parameters global_bad_probability short_host_probability exists_survivors trim_survivors
   ell_lt_of_host visible_gap_of_inputs visible_gap)

end ErdosSwarm.Erdos530Gap.Plan
