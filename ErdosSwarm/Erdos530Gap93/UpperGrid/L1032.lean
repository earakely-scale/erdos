import ErdosSwarm.Erdos530Gap93.UpperGrid.L1024

/-!
# Kernel replay for length 1032 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1032 1032 1032

theorem through1032 : Band 128 130 := joinBands through1024 band1032

end ErdosSwarm.Erdos530Gap93.UpperGrid
