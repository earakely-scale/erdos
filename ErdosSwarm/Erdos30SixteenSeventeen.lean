import ErdosSwarm.Erdos30
import ErdosSwarm.Erdos30Search

/-!
# Erdős Problem 30 for intervals of lengths 16 and 17

The verified difference search excludes six marks in `[1, 17]`. By monotonicity
this also bounds `h 16`, and the five marks in `[1, 12]` fit in both intervals.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- Seventeen positions still admit at most five Sidon marks. -/
theorem h_seventeen : h 17 = 5 :=
  le_antisymm (Nat.le_of_lt_succ (h_lt_of_noExt (by decide +kernel)))
    (five_le_h_twelve.trans (h_mono (by decide)))

/-- The same maximum holds for sixteen positions. -/
theorem h_sixteen : h 16 = 5 :=
  le_antisymm ((h_mono (by decide : 16 ≤ 17)).trans h_seventeen.le)
    (five_le_h_twelve.trans (h_mono (by decide)))

end ErdosSwarm.Erdos30
