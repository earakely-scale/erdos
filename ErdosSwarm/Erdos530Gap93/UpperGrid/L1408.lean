import ErdosSwarm.Erdos530Gap93.UpperGrid.L1448

/-!
# Kernel replay for lengths 1408 through 1440 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1408 1408 1440

theorem from1408 : Band 176 193 := joinBands band1408 from1448

end ErdosSwarm.Erdos530Gap93.UpperGrid
