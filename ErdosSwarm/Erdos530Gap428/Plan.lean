import ErdosSwarm.Erdos530Gap428.Main

/-!
# Former proof plan for the 427/428 bound in Erdős #530

All eight inputs of the plan are proved. The conditional argument is in `Assembly.lean`
and the unconditional theorem `visible_gap_428` is in `Main.lean`, which the library
root imports. The original names remain available for checks that import this module.
-/

namespace ErdosSwarm.Erdos530Gap428.Plan

export ErdosSwarm.Erdos530Gap428
  (fair_coin_pair cut_collision_le missing_energy_le tent_dual interpolate_grid
   grid_convolution row_certificate entropy_and_error CoverInputs Inputs fingerprintFamily
   covering359_of_inputs visible_gap_428_of_inputs inputs visible_gap_428)

end ErdosSwarm.Erdos530Gap428.Plan
