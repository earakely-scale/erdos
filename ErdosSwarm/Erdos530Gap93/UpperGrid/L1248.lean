import ErdosSwarm.Erdos530Gap93.UpperGrid.L1264

/-!
# Kernel replay for lengths 1248 through 1256 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1248 1248 1256

theorem from1248 : Band 156 193 := joinBands band1248 from1264

end ErdosSwarm.Erdos530Gap93.UpperGrid
