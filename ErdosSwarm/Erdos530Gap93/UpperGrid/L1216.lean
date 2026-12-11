import ErdosSwarm.Erdos530Gap93.UpperGrid.L1232

/-!
# Kernel replay for lengths 1216 through 1224 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1216 1216 1224

theorem from1216 : Band 152 193 := joinBands band1216 from1232

end ErdosSwarm.Erdos530Gap93.UpperGrid
