import ErdosSwarm.Erdos530Gap93.ProgressionRows.Ends648
import ErdosSwarm.Erdos530Gap93.ProgressionRows.Ends656
import ErdosSwarm.Erdos530Gap93.ProgressionRows.Ends664
import ErdosSwarm.Erdos530Gap93.ProgressionRows.Ends672
import ErdosSwarm.Erdos530Gap93.ProgressionRows.Ends680
import ErdosSwarm.Erdos530Gap93.ProgressionRows.Ends688

/-!
# Edge rows at the six progression lengths 648 through 688 for Erdős #530

At these lengths every center `0, …, n / 2` is admissible and no arm is capped, so no shoulder
is required. At 648 the edge shifts `s ≤ 327` and `s > n − 327` cover all of `0, …, 648`. From
656 on they leave a gap, and an edge-index interval that crosses index 327 has two physical
segments. Each length is replayed in its own module `ProgressionRows.Ends<n>` with the endpoint
lists of `batch-progression-specs.txt`.
-/

namespace ErdosSwarm.Erdos530Gap93.ProgressionRows

open EdgeCenters

/-- `EdgeCenters.LengthRows n` for every multiple of eight from 648 through 688. -/
theorem lengthRows_648_688 {n : ℕ} (h₀ : 648 ≤ n) (h₁ : n ≤ 688) (h8 : 8 ∣ n) :
    LengthRows n := by
  obtain ⟨k, rfl⟩ := h8
  have hk : k = 81 ∨ k = 82 ∨ k = 83 ∨ k = 84 ∨ k = 85 ∨ k = 86 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [lengthRows_648, lengthRows_656, lengthRows_664, lengthRows_672, lengthRows_680,
    lengthRows_688]

end ErdosSwarm.Erdos530Gap93.ProgressionRows
