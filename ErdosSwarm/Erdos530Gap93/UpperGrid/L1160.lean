import ErdosSwarm.Erdos530Gap93.UpperGrid.L1152

/-!
# Kernel replay for length 1160 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1160 1160 1160

theorem through1160 : Band 128 146 := joinBands through1152 band1160

end ErdosSwarm.Erdos530Gap93.UpperGrid
