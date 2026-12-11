import ErdosSwarm.Erdos530Gap93.UpperGrid.L1200

/-!
# Kernel replay for lengths 1184 through 1192 of the upper progression
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

certify_upper_band band1184 1184 1192

theorem from1184 : Band 148 193 := joinBands band1184 from1200

end ErdosSwarm.Erdos530Gap93.UpperGrid
