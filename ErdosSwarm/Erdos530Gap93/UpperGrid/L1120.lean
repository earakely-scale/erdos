import ErdosSwarm.Erdos530Gap93.UpperGrid.L1112

/-!
# Kernel replay for length 1120 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1120 1120 1120

theorem through1120 : Band 128 141 := joinBands through1112 band1120

end ErdosSwarm.Erdos530Gap93.UpperGrid
