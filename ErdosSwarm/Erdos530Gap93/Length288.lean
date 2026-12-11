import ErdosSwarm.Erdos530Gap93.BoundaryReplay
import ErdosSwarm.Erdos530Gap93.EdgeCenters
import ErdosSwarm.Erdos530Gap93.ReplayTables

/-!
# Edge rows at length 288 for Erdős #530

At this length the 145 centers have no arm cuts, and every shift is an edge shift.
The committed interval file supplies the inclusive right endpoints. The kernel
runs the shared endpoint checker with the cached lookup and five-tent decoder.
-/

namespace ErdosSwarm.Erdos530Gap93.Length288

-- Read successive blocks of n:i:lo:hi records. A block starts at zero and ends at 288.
private def readEndpoints (source : String) : Option (List (List ℕ)) := do
  let mut blocks : Array (List ℕ) := #[]
  let mut next := 0
  for line in source.trimAsciiEnd.toString.splitOn "\n" do
    let [some 288, some i, some lo, some hi] := (line.splitOn ":").map String.toNat? | none
    if lo == 0 then
      guard (i = blocks.size ∧ (i = 0 ∨ next = 289))
      blocks := blocks.push []
      next := 0
    guard (i + 1 = blocks.size ∧ lo = next ∧ lo ≤ hi ∧ hi ≤ 288)
    blocks := blocks.modify i (hi :: ·)
    next := hi + 1
  guard (next = 289 ∧ blocks.size = 145)
  return blocks.toList.map List.reverse

/-- Right endpoints in increasing center order, read from the batch certificate. -/
def endpoints : List (List ℕ) := eval% (readEndpoints
  (include_str "../../experiments/erdos530/plan-93/batch-288-specs.txt")).getD []

/-- Check one center against a list of inclusive right endpoints. -/
def checkCenter (i : ℕ) (ends : List ℕ) : Bool :=
  BoundaryReplay.checkEnds ReplayTables.decoder (ReplayTables.row 288 i) i (288 - i) ends

private def passes (i : ℕ) : Bool := checkCenter i (endpoints.getD i [])

-- Reduce one center per kernel proof. The five blocks cover 0 through 144.
private abbrev Checked (start : ℕ) := ∀ k : Fin 29, passes (start + k.val) = true

private theorem centers0 : Checked 0 := by intro k; fin_cases k <;> decide +kernel
private theorem centers29 : Checked 29 := by intro k; fin_cases k <;> decide +kernel
private theorem centers58 : Checked 58 := by intro k; fin_cases k <;> decide +kernel
private theorem centers87 : Checked 87 := by intro k; fin_cases k <;> decide +kernel
private theorem centers116 : Checked 116 := by intro k; fin_cases k <;> decide +kernel

private theorem checkedBlock (b : Fin 5) : Checked (29 * b.val) := by
  fin_cases b
  exacts [centers0, centers29, centers58, centers87, centers116]

private theorem passes_of_le {i : ℕ} (hi : 2 * i ≤ 288) : passes i = true := by
  have h := checkedBlock ⟨i / 29, by omega⟩ ⟨i % 29, Nat.mod_lt i (by decide)⟩
  simpa only [Nat.div_add_mod] using h

/-- For every admissible center at length 288, every physical shift has a real row witness. -/
theorem rows {i s : ℕ} (hi : 2 * i ≤ 288) (hs : s ≤ 288) :
    ∃ c : Nodes 288 → ℝ, RowOK 288 i s c := by
  let b := 288 - i
  have hn : i + b = 288 := by dsimp [b]; omega
  have h := passes_of_le hi
  change BoundaryReplay.checkEnds _ (ReplayTables.row 288 i) i b _ = true at h
  rw [← hn] at h hs ⊢
  obtain ⟨c, hrow, _⟩ := BoundaryReplay.rows_of_checkEnds
    (congrArg CombinedDecoder.Tables.finalTents ReplayTables.decoder_eq)
    (ReplayTables.row_eq (i + b) i) (by omega) (by omega) h s hs (Or.inl (by omega))
  exact ⟨c, hrow⟩

/-- The length-288 input to the assembly over all admissible lengths. -/
theorem lengthRows : EdgeCenters.LengthRows 288 := by
  intro i hi s hs _
  obtain ⟨hin, hab, _⟩ := EdgeCenters.mem_centers.mp hi
  obtain ⟨c, hc⟩ := rows (i := i) (by omega) hs
  exact ⟨c, hc, by omega, by omega⟩

end ErdosSwarm.Erdos530Gap93.Length288
