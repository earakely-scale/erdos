import ErdosSwarm.Erdos530Gap93.EdgeCenters
import ErdosSwarm.Erdos530Gap93.ReplayTables

/-!
# Checked edge rows at lengths 769 and 1536 for Erdős #530

At one center, the inclusive right endpoints determine a partition of the edge-shift
indices. `checkEnds` reconstructs the intervals and checks the five-tent cost on their
physical segments with the cuts prescribed by the two arms. A successful check supplies
one row witness satisfying all the applicable shoulder conditions at each edge shift.

The endpoints below come from `experiments/erdos530/plan-93/batch-boundary-specs.txt`.
Each length has one admissible center. At length 1536 both arms require a shoulder.
-/

namespace ErdosSwarm.Erdos530Gap93.BoundaryReplay

open CombinedDecoder EdgeCover EdgeCenters

/-- Recover the inclusive intervals from their right endpoints, starting at `lo`. -/
def intervalsFrom (lo : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | hi :: rest => (lo, hi) :: intervalsFrom (hi + 1) rest

/-- Check the complete partition, then the cost of each interval with its prescribed cuts. -/
def checkEnds (tb : Tables) (row : List (ℕ × ℕ) → ℕ) (a b : ℕ) (ends : List ℕ) : Bool :=
  let n := a + b
  let records := intervalsFrom 0 ends
  checkCover n (fun _ => true) records && records.all fun p =>
    decide (cost tb n a (row (segments n p.1 p.2)) (armCuts a b) ≤ limit n)

/-- At every physical edge shift of a passing center, one witness satisfies the row bound
and both conditional shoulders. -/
theorem rows_of_checkEnds {tb : Tables} (ht : tb.finalTents = tableSpec.finalTents)
    {a b : ℕ} {row : List (ℕ × ℕ) → ℕ}
    (hrow : ∀ segs, row segs = FastLookup.fastRow (a + b) a segs)
    (hn₀ : 288 ≤ a + b) (hn₁ : a + b ≤ 1536) {ends : List ℕ}
    (h : checkEnds tb row a b ends = true) :
    ∀ s ≤ a + b, (s ≤ 327 ∨ a + b < s + 327) →
      ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
        (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c) := by
  obtain ⟨hcover, hcosts⟩ := Bool.and_eq_true_iff.mp h
  apply rows_of_checkCover hcover
  intro p hp _ hsegs s hs
  obtain ⟨⟨lo, hi⟩, hmem, hlo, hhi⟩ := hs
  have hcost := of_decide_eq_true (List.all_eq_true.mp hcosts p hp)
  rw [hrow] at hcost
  exact ⟨_, FastLookup.rowOK_and_shoulders_of_cost_fastRow (fun q hq => (hsegs q hq).2)
    hmem hlo hhi tb (armCuts a b) ht hn₀ hn₁ (fun _ hq =>
      ⟨(armCuts_valid hq).1, (armCuts_valid hq).2.1⟩) hcost⟩

/-- Right endpoints for the single admissible center at length 769. -/
def ends769 : List ℕ :=
  [431, 504, 516, 524, 531, 537, 543, 548, 553, 557, 561, 565, 569, 572,
   575, 578, 581, 585, 589, 593, 597, 601, 605, 609, 614, 621, 637, 654]

/-- Right endpoints for the single admissible center at length 1536. -/
def ends1536 : List ℕ := [49, 73, 98, 136, 490, 547, 574, 598, 633, 654]

/-- Every edge shift at length 769 has a row with the right shoulder. -/
theorem lengthRows_769 : LengthRows 769 := by
  intro i hi
  rw [show centers 769 = [1] by decide] at hi
  obtain rfl := List.mem_singleton.mp hi
  exact rows_of_checkEnds (a := 1) (b := 768) (ends := ends769)
    (congrArg Tables.finalTents ReplayTables.decoder_eq) (ReplayTables.row_eq 769 1)
    (by decide) (by decide) (by decide +kernel)

/-- Every edge shift at length 1536 has a row with both shoulders. -/
theorem lengthRows_1536 : LengthRows 1536 := by
  intro i hi
  rw [show centers 1536 = [768] by decide] at hi
  obtain rfl := List.mem_singleton.mp hi
  exact rows_of_checkEnds (a := 768) (b := 768) (ends := ends1536)
    (congrArg Tables.finalTents ReplayTables.decoder_eq) (ReplayTables.row_eq 1536 768)
    (by decide) (by decide) (by decide +kernel)

end ErdosSwarm.Erdos530Gap93.BoundaryReplay
