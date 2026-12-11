import ErdosSwarm.Erdos530Gap93.UpperGrid.L1408

/-!
# Kernel replay for lengths 1376 through 1400 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1376 1376 1400

theorem from1376 : Band 172 193 := joinBands band1376 from1408

end ErdosSwarm.Erdos530Gap93.UpperGrid
