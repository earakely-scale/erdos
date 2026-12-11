import ErdosSwarm.Erdos530Gap93.Main93
import ErdosSwarm.Erdos530Gap93.EdgeCenters
import ErdosSwarm.Erdos530Gap93.Length288
import ErdosSwarm.Erdos530Gap93.ShortLengths
import ErdosSwarm.Erdos530Gap93.ProgressionRows
import ErdosSwarm.Erdos530Gap93.LengthsMid
import ErdosSwarm.Erdos530Gap93.UpperGrid
import ErdosSwarm.Erdos530Gap93.CappedReplay

/-!
# Erdős #530: the 93/100 row at `2^332`, with no open obligations

The last obligation of the plan in `Plan.lean`, G1a′–G1c′ `edge_rows`, follows from the
accepted per-length replays. `EdgeCenters.edgeRows_of_lengthRows` needs
`EdgeCenters.LengthRows n` for every `n ∈ EdgeCenters.lengths`, i.e. `288 ≤ n ≤ 1536`:

* `n = 288`: `Length288.lengthRows`;
* `296 ≤ n ≤ 640`, `8 ∣ n`: `ShortLengths.lengthRows`;
* `648 ≤ n ≤ 688`, `8 ∣ n`: `ProgressionRows.lengthRows_648_688`;
* `696 ≤ n ≤ 1016`, `8 ∣ n`: `LengthsMid.lengthRows`;
* `1024 ≤ n ≤ 1536`, `8 ∣ n`: `UpperGrid.lengthRows`;
* `8 ∤ n`: `CappedReplay.lengthRows_of_not_dvd` (only the capped centers).

`Main93.visible_gap_93_of_edge_rows` then gives `ℓ(N) < (93/100)√N` for all `N ≥ 2^332`.
The namespace `Final93` keeps these names apart from `Plan.lean`, which imports the library
root and declares `edge_rows` and `visible_gap_93` itself.
-/

namespace ErdosSwarm.Erdos530Gap93.Final93

open EdgeCenters

/-- Every progression length `288 ≤ n ≤ 1536` has rows at all of its centers. -/
theorem lengthRows_all : ∀ n ∈ lengths, LengthRows n := by
  intro n hn
  obtain ⟨h0, h1⟩ := mem_lengths.1 hn
  by_cases h8 : 8 ∣ n
  · rcases (by omega : n = 288 ∨ (296 ≤ n ∧ n ≤ 640) ∨ (648 ≤ n ∧ n ≤ 688) ∨
        (696 ≤ n ∧ n ≤ 1016) ∨ (1024 ≤ n ∧ n ≤ 1536)) with
      rfl | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Length288.lengthRows
    · exact ShortLengths.lengthRows n a b h8
    · exact ProgressionRows.lengthRows_648_688 a b h8
    · exact LengthsMid.lengthRows a b h8
    · exact UpperGrid.lengthRows n a b h8
  · exact CappedReplay.lengthRows_of_not_dvd h8

/-- G1a′–G1c′: the edge rows of `Data.lean`, with no hypotheses. -/
theorem edge_rows : EdgeRows :=
  edgeRows_of_lengthRows lengthRows_all

/-- **Erdős #530, 93/100 row.** For every `N ≥ 2^332`, `ℓ(N) < (93/100)√N`. -/
theorem visible_gap_93 :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N :=
  visible_gap_93_of_edge_rows edge_rows

end ErdosSwarm.Erdos530Gap93.Final93
