import ErdosSwarm.Erdos530Gap93.UpperGrid.L1280

/-!
# Kernel replay for lengths 1264 through 1272 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1264 1264 1272

theorem from1264 : Band 158 193 := joinBands band1264 from1280

end ErdosSwarm.Erdos530Gap93.UpperGrid
