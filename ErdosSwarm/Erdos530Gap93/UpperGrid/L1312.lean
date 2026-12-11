import ErdosSwarm.Erdos530Gap93.UpperGrid.L1328

/-!
# Kernel replay for lengths 1312 through 1320 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1312 1312 1320

theorem from1312 : Band 164 193 := joinBands band1312 from1328

end ErdosSwarm.Erdos530Gap93.UpperGrid
