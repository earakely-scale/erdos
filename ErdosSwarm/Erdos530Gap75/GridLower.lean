import ErdosSwarm.Erdos530Gap75.GridBlocks
import ErdosSwarm.Erdos530Gap75.GridSound

/-! # The 74/75 grid certificate for the published allocation -/

namespace ErdosSwarm.Erdos530Gap75

/-- The checked rectangle containing `(i, l - i)` certifies the grid inequality in
the numbering from that end of the overlap. -/
theorem numberedLower_alloc32 (l i : ℕ) (hi : i ≤ l) (hl : l ≤ 512) :
    NumberedLower alloc32 l i := by
  obtain ⟨row, _, hlo, hhi, rect, bins, level, ⟨ha, hb, hc, hd⟩, hblock⟩ :=
    grid_blocks75 l i hi hl
  exact numberedLower_of_blockOK75 row.mem (alloc32_profile_shape row.entry row.mem)
    (fun _ hband _ hx => row.profiles.prof75_left hband hx)
    (fun hr _ hband _ hx => row.profiles.prof75_right hr hband hx)
    hblock hlo hhi ha hb (by omega) (by omega)

/-- The published allocation gives a score strictly above `32 + 2/1000` for every
admissible placement, including the average of the two numberings at full overlap. -/
theorem gridLower_alloc32 : GridLower alloc32 :=
  gridLower_of_numbered_nat numberedLower_alloc32

/-- **A3b.** The published `R = 32` table witnesses the grid bound used by the cover. -/
theorem grid_lower : ∃ P : Allocation, GridLower P := ⟨alloc32, gridLower_alloc32⟩

end ErdosSwarm.Erdos530Gap75
