import ErdosSwarm.Erdos530Gap93.UpperGrid.L1216

/-!
# Kernel replay for lengths 1200 through 1208 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1200 1200 1208

theorem from1200 : Band 150 193 := joinBands band1200 from1216

end ErdosSwarm.Erdos530Gap93.UpperGrid
