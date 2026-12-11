import ErdosSwarm.Erdos530Gap93.UpperGrid.L1056

/-!
# Kernel replay for length 1064 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1064 1064 1064

theorem through1064 : Band 128 134 := joinBands through1056 band1064

end ErdosSwarm.Erdos530Gap93.UpperGrid
