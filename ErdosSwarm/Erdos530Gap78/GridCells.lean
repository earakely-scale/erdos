import ErdosSwarm.Erdos530Gap78.GridData78.C00
import ErdosSwarm.Erdos530Gap78.GridData78.C01
import ErdosSwarm.Erdos530Gap78.GridData78.C02
import ErdosSwarm.Erdos530Gap78.GridData78.C03

/-!
# The stored grid certificate of the 77/78 cover passes `gridCheck78` (brief A3b-3)

`experiments/erdos530/grid-certificate-78/row.json` certifies the `R = 32` grid inequality
of the 77/78 cover for the centres `0, …, 384` with 113 centre intervals, 115 box witnesses
and 2,791 blocks of peak distances. `gen_shards.py` in that folder writes its entries to
`GridData78/C00.lean, …, C03.lean`, where the kernel evaluates `gridCheck78`
(`GridCheck.lean`) on each of them. Here the four shards are put together.

`gridCheck78 first last ws left right = true` says that the entry is well formed
(`first ≤ last ≤ 384`, the levels are in range) and that, in each orientation, its blocks are
consecutive, cover the peak distances `0, …, 217`, and each passes the integer form of
inequality (3) of the certificate's note with the witness it names. So `grid_cells78` says
that every centre `i ≤ 384`, with either orientation and every peak distance `p ≤ 217`, is
covered by a checked block. That `gridCheck78 = true` gives the real inequality for the mass
vectors is brief A3b-2; the centres `385, …, 768` follow by reflection in brief A3b-4.
-/

namespace ErdosSwarm.Erdos530Gap78

open GridData78

/-- Every centre `i ≤ 384` lies in a centre interval `first ≤ i ≤ last` of the stored
certificate, and the kernel's test `gridCheck78` passes on that interval's witnesses and its
blocks in both orientations. -/
theorem grid_cells78 (i : ℕ) (hi : i ≤ 384) :
    ∃ first last ws left right,
      first ≤ i ∧ i ≤ last ∧ gridCheck78 first last ws left right = true := by
  by_cases h0 : i ≤ 57
  · exact shard0 i h0
  by_cases h1 : i ≤ 132
  · exact shard1 i (by omega) h1
  by_cases h2 : i ≤ 252
  · exact shard2 i (by omega) h2
  exact shard3 i (by omega) hi

end ErdosSwarm.Erdos530Gap78
