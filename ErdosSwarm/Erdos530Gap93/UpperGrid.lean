import ErdosSwarm.Erdos530Gap93.UpperGrid.L1176
import ErdosSwarm.Erdos530Gap93.UpperGrid.L1184

/-!
# Edge rows for all progression lengths from 1024 to 1536

The two groups of kernel replay modules meet at lengths 1176 and 1184.
Together they cover 8,385 centers with a common ten-interval partition.
`experiments/erdos530/plan-93/UPPER-GRID.md` gives the endpoint generator,
independent integer check and replay timings.
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

/-- Every admissible center and edge shift of these 65 lengths has a row witness,
with both arm-shoulder conditions on that witness. -/
theorem lengthRows (n : ℕ) (hlo : 1024 ≤ n) (hhi : n ≤ 1536) (h8 : 8 ∣ n) :
    EdgeCenters.LengthRows n := by
  obtain ⟨k, rfl⟩ := h8
  exact joinBands through1176 from1184 k (by omega) (by omega)

end ErdosSwarm.Erdos530Gap93.UpperGrid
