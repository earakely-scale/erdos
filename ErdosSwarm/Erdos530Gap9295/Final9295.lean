import ErdosSwarm.Erdos530Gap9295.Main9295
import ErdosSwarm.Erdos530Gap9295.OddCapped
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R300_418
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R420_506
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R508_578
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R580_640
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R642_696
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R698_746
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R748_792
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R794_842
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R844_894
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R896_950
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R952_1010
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R1012_1074
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R1076_1146
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R1148_1230
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R1232_1340
import ErdosSwarm.Erdos530Gap9295.EdgeReplay.R1342_1536

/-!
# Erdős #530 at the four-fifths split

The sixteen replay ranges cover all 619 even lengths from 300 through 1536.
At odd lengths the only admissible centers have right arm 768, and
`edgeRows_of_even` supplies their rows from the capped replay. Together these
certificates discharge the edge-row hypothesis in `Main9295`.
-/

namespace ErdosSwarm.Erdos530Gap9295.Final9295

open EdgeReplay Filter

private abbrev EvenRows (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → 2 ∣ n → EdgeCenters.LengthRows n

private theorem append_even_rows {lo mid hi : ℕ} (left : EvenRows lo mid)
    (hmid : 2 ∣ mid) (right : EvenRows (mid + 2) hi) : EvenRows lo hi := by
  intro n hlo hhi heven
  by_cases h : n ≤ mid
  · exact left n hlo h heven
  · exact right n (by omega) hhi heven

/-- All edge shifts of every admissible arm pair have a row with the required shoulders. -/
theorem edge_rows : EdgeRows := by
  apply edgeRows_of_even
  apply EdgeCenters.even_rows_of_lengthRows
  refine append_even_rows R300_418.lengthRows (by decide) ?_
  refine append_even_rows R420_506.lengthRows (by decide) ?_
  refine append_even_rows R508_578.lengthRows (by decide) ?_
  refine append_even_rows R580_640.lengthRows (by decide) ?_
  refine append_even_rows R642_696.lengthRows (by decide) ?_
  refine append_even_rows R698_746.lengthRows (by decide) ?_
  refine append_even_rows R748_792.lengthRows (by decide) ?_
  refine append_even_rows R794_842.lengthRows (by decide) ?_
  refine append_even_rows R844_894.lengthRows (by decide) ?_
  refine append_even_rows R896_950.lengthRows (by decide) ?_
  refine append_even_rows R952_1010.lengthRows (by decide) ?_
  refine append_even_rows R1012_1074.lengthRows (by decide) ?_
  refine append_even_rows R1076_1146.lengthRows (by decide) ?_
  refine append_even_rows R1148_1230.lengthRows (by decide) ?_
  refine append_even_rows R1232_1340.lengthRows (by decide) ?_
  exact R1342_1536.lengthRows

/-- For every `N ≥ 2^480`, the largest guaranteed Sidon subset has size below `0.929495 √N`. -/
theorem visible_gap_9295 :
    ∀ N : ℕ, 2 ^ 480 ≤ N → (Erdos530FC.ell N : ℝ) < coeff * Real.sqrt N :=
  visible_gap_9295_of_edge_rows edge_rows

/-- The normalized Sidon guarantee has limsup strictly below `0.9295`. -/
theorem limsup_lt :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop < 9295 / 10000 :=
  limsup_lt_of_edge_rows edge_rows

end ErdosSwarm.Erdos530Gap9295.Final9295
