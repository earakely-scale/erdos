import ErdosSwarm.Erdos530Gap93.UpperGrid.L1080

/-!
# Kernel replay for length 1088 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1088 1088 1088

theorem through1088 : Band 128 137 := joinBands through1080 band1088

end ErdosSwarm.Erdos530Gap93.UpperGrid
