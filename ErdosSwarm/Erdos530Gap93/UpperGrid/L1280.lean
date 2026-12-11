import ErdosSwarm.Erdos530Gap93.UpperGrid.L1296

/-!
# Kernel replay for lengths 1280 through 1288 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1280 1280 1288

theorem from1280 : Band 160 193 := joinBands band1280 from1296

end ErdosSwarm.Erdos530Gap93.UpperGrid
