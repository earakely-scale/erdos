import ErdosSwarm.Erdos530Gap93.UpperGrid.L1312

/-!
# Kernel replay for lengths 1296 through 1304 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1296 1296 1304

theorem from1296 : Band 162 193 := joinBands band1296 from1312

end ErdosSwarm.Erdos530Gap93.UpperGrid
