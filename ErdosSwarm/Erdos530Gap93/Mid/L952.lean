import ErdosSwarm.Erdos530Gap93.MidReplay

/-!
# Edge rows at length 952 for Erdős #530

The 293 centers 184 through 476 are checked against their endpoint lists from
`experiments/erdos530/plan-93/mid-ends.txt`, with one kernel reduction per center, in blocks of at most 25.
-/

namespace ErdosSwarm.Erdos530Gap93.Mid.L952

open MidReplay

/-- The endpoint lists of the centers of length 952, in increasing center order. -/
def endpoints : List (List ℕ) := eval% (read 952
  (include_str "../../../experiments/erdos530/plan-93/mid-ends.txt")).getD []

private theorem block0 : Checked 952 endpoints 0 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block25 : Checked 952 endpoints 25 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block50 : Checked 952 endpoints 50 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block75 : Checked 952 endpoints 75 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block100 : Checked 952 endpoints 100 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block125 : Checked 952 endpoints 125 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block150 : Checked 952 endpoints 150 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block175 : Checked 952 endpoints 175 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block200 : Checked 952 endpoints 200 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block225 : Checked 952 endpoints 225 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block250 : Checked 952 endpoints 250 25 := by
  intro j; fin_cases j <;> decide +kernel
private theorem block275 : Checked 952 endpoints 275 18 := by
  intro j; fin_cases j <;> decide +kernel

/-- Every edge shift of every center of length 952 has a row witness. -/
theorem lengthRows : EdgeCenters.LengthRows 952 := by
  refine lengthRows_of_passes (ends := endpoints) (by decide) (by decide) fun k hk => ?_
  by_cases h : k < 25
  · exact passes_of_checked block0 (by omega) (by omega)
  by_cases h : k < 50
  · exact passes_of_checked block25 (by omega) (by omega)
  by_cases h : k < 75
  · exact passes_of_checked block50 (by omega) (by omega)
  by_cases h : k < 100
  · exact passes_of_checked block75 (by omega) (by omega)
  by_cases h : k < 125
  · exact passes_of_checked block100 (by omega) (by omega)
  by_cases h : k < 150
  · exact passes_of_checked block125 (by omega) (by omega)
  by_cases h : k < 175
  · exact passes_of_checked block150 (by omega) (by omega)
  by_cases h : k < 200
  · exact passes_of_checked block175 (by omega) (by omega)
  by_cases h : k < 225
  · exact passes_of_checked block200 (by omega) (by omega)
  by_cases h : k < 250
  · exact passes_of_checked block225 (by omega) (by omega)
  by_cases h : k < 275
  · exact passes_of_checked block250 (by omega) (by omega)
  exact passes_of_checked block275 (by omega) (by omega)

end ErdosSwarm.Erdos530Gap93.Mid.L952
