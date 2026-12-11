import ErdosSwarm.Erdos530Gap93.UpperGrid.L1104

/-!
# Kernel replay for length 1112 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1112 1112 1112

theorem through1112 : Band 128 140 := joinBands through1104 band1112

end ErdosSwarm.Erdos530Gap93.UpperGrid
