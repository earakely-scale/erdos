import ErdosSwarm.Erdos530Gap93.BoundaryReplay
import ErdosSwarm.Erdos530Gap93.EdgeCenters
import ErdosSwarm.Erdos530Gap93.ReplayTables

/-!
# Shared endpoint replay for the progression lengths 296 through 640 (Erdős #530)

At a length `n ≤ 654` every shift `0, …, n` is an edge shift and no arm needs a cut.
One committed file per length lists, for every center `i ≤ n / 2`, the inclusive right
endpoints of a partition of the shifts. `checkCenter` runs the accepted endpoint checker
`BoundaryReplay.checkEnds` with the cached lookup and five-tent decoder of `ReplayTables`.
`lengthRows_of_passes` turns passing checks at all centers into `EdgeCenters.LengthRows n`.
-/

namespace ErdosSwarm.Erdos530Gap93.ShortLengths

/-- Read one length's endpoint file. Line `i` is `i:e₁,…,eₖ`, the right endpoints of
center `i`, ending at `n`. The file must list the centers `0, …, n / 2` in order. -/
def readEnds (n : ℕ) (source : String) : Option (List (List ℕ)) := do
  let mut blocks : Array (List ℕ) := #[]
  for line in source.trimAsciiEnd.toString.splitOn "\n" do
    let [head, body] := line.splitOn ":" | none
    let some i := head.toNat? | none
    guard (i = blocks.size)
    let ends ← (body.splitOn ",").mapM String.toNat?
    guard (ends.getLast? = some n)
    blocks := blocks.push ends
  guard (2 * blocks.size = n + 2)
  return blocks.toList

/-- Check center `i` of length `n` against a list of inclusive right endpoints. -/
def checkCenter (n i : ℕ) (ends : List ℕ) : Bool :=
  BoundaryReplay.checkEnds ReplayTables.decoder (ReplayTables.row n i) i (n - i) ends

/-- Center `i` passes if it lies past the middle or its endpoint list checks. -/
def passes (n : ℕ) (ends : List (List ℕ)) (i : ℕ) : Bool :=
  n < 2 * i || checkCenter n i (ends.getD i [])

/-- A passing center of a length in `[288, 654]` has rows at every shift. -/
theorem centerRows_of_checkCenter {n i : ℕ} (hn₀ : 288 ≤ n) (hn₁ : n ≤ 654) (hi : 2 * i ≤ n)
    {ends : List ℕ} (h : checkCenter n i ends = true) : EdgeCenters.CenterRows n i := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ n by omega)
  intro s hs hedge
  rw [checkCenter, Nat.add_sub_cancel_left] at h
  obtain ⟨c, hrow, -, -⟩ := BoundaryReplay.rows_of_checkEnds
    (congrArg CombinedDecoder.Tables.finalTents ReplayTables.decoder_eq)
    (ReplayTables.row_eq (i + b) i) hn₀ (by omega) h s hs hedge
  exact ⟨c, hrow, fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩

/-- Passing checks at all centers `2 * i ≤ n` give the edge rows of the length. -/
theorem lengthRows_of_passes {n : ℕ} (hn₀ : 288 ≤ n) (hn₁ : n ≤ 654) {ends : List (List ℕ)}
    (h : ∀ i, 2 * i ≤ n → passes n ends i = true) : EdgeCenters.LengthRows n := by
  intro i hi
  obtain ⟨-, hab, -⟩ := EdgeCenters.mem_centers.mp hi
  have hi₂ : 2 * i ≤ n := by omega
  have hp := h i hi₂
  simp only [passes, Bool.or_eq_true, decide_eq_true_eq] at hp
  exact centerRows_of_checkCenter hn₀ hn₁ hi₂ (hp.resolve_left (by omega))

/-- Blocks of `B` consecutive centers, starting at the multiples of `B` below `B * m`,
cover every center once `n < 2 * (B * m)`. -/
theorem passes_of_blocks {n B m : ℕ} {ends : List (List ℕ)} (hB : 0 < B)
    (hm : n < 2 * (B * m))
    (h : ∀ b : Fin m, ∀ k : Fin B, passes n ends (B * b.val + k.val) = true) :
    ∀ i, 2 * i ≤ n → passes n ends i = true := by
  intro i hi
  have hlt : i < B * m := by omega
  have hb : i / B < m := (Nat.div_lt_iff_lt_mul hB).2 (by rw [Nat.mul_comm]; exact hlt)
  simpa only [Nat.div_add_mod] using h ⟨i / B, hb⟩ ⟨i % B, Nat.mod_lt i hB⟩

end ErdosSwarm.Erdos530Gap93.ShortLengths
