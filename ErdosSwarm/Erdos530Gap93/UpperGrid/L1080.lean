import ErdosSwarm.Erdos530Gap93.UpperGrid.L1072

/-!
# Kernel replay for length 1080 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1080 1080 1080

theorem through1080 : Band 128 136 := joinBands through1072 band1080

end ErdosSwarm.Erdos530Gap93.UpperGrid
