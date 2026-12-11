import ErdosSwarm.Erdos530Gap93.UpperGrid.L1128

/-!
# Kernel replay for length 1136 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1136 1136 1136

theorem through1136 : Band 128 143 := joinBands through1128 band1136

end ErdosSwarm.Erdos530Gap93.UpperGrid
