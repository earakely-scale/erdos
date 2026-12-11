import ErdosSwarm.Erdos530Gap93.UpperGrid.L1120

/-!
# Kernel replay for length 1128 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1128 1128 1128

theorem through1128 : Band 128 142 := joinBands through1120 band1128

end ErdosSwarm.Erdos530Gap93.UpperGrid
