import ErdosSwarm.Erdos530Gap93.UpperGrid.L1032

/-!
# Kernel replay for length 1040 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1040 1040 1040

theorem through1040 : Band 128 131 := joinBands through1032 band1040

end ErdosSwarm.Erdos530Gap93.UpperGrid
