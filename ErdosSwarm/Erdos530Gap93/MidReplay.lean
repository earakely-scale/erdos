import ErdosSwarm.Erdos530Gap93.BoundaryReplay
import ErdosSwarm.Erdos530Gap93.EdgeCenters
import ErdosSwarm.Erdos530Gap93.ReplayTables

/-!
# Shared endpoint replay for the progression lengths 696 through 1016 of Erdős #530

The file `experiments/erdos530/plan-93/mid-ends.txt` gives, for every center of every length
`n` with `696 ≤ n ≤ 1016` and `8 ∣ n`, one line `n:i:e₁,…,e_k` of inclusive right endpoints of
the edge-shift indices. `read n` collects the lists of length `n` in increasing center order,
starting at the first center `n - 768` (natural subtraction). Each per-length module checks the
lists with `BoundaryReplay.checkEnds` in blocks of centers, and `lengthRows_of_passes` turns
the checks into `EdgeCenters.LengthRows n`. The capped center `n - 768` of a length `n ≥ 768`
gets the cut prescribed by its right arm `768` through `EdgeCover.armCuts`.
-/

namespace ErdosSwarm.Erdos530Gap93.MidReplay

open EdgeCenters

/-- The endpoint lists of length `n`, read from lines `n:i:e₁,…,e_k` in increasing `i`. -/
def read (n : ℕ) (source : String) : Option (List (List ℕ)) := do
  let mut blocks : Array (List ℕ) := #[]
  for line in source.trimAsciiEnd.toString.splitOn "\n" do
    let [m, i, ends] := line.splitOn ":" | none
    let some m := m.toNat? | none
    if m == n then
      let some i := i.toNat? | none
      guard (i = n - 768 + blocks.size)
      let some ends := ((ends.splitOn ",").map String.toNat?).allSome | none
      blocks := blocks.push ends
  guard (n - 768 + blocks.size = n / 2 + 1)
  return blocks.toList

/-- Check one center of length `n` against its inclusive right endpoints. -/
def checkCenter (n i : ℕ) (ends : List ℕ) : Bool :=
  BoundaryReplay.checkEnds ReplayTables.decoder (ReplayTables.row n i) i (n - i) ends

/-- The `k`-th center `n - 768 + k` of length `n` passes with the `k`-th endpoint list. -/
def passes (n : ℕ) (ends : List (List ℕ)) (k : ℕ) : Bool :=
  checkCenter n (n - 768 + k) (ends.getD k [])

/-- A block of `len` consecutive centers, starting with the `start`-th, passes. -/
def blockOK (n : ℕ) (ends : List (List ℕ)) (start len : ℕ) : Bool :=
  (List.range' start len).all (passes n ends)

theorem passes_of_blockOK {n : ℕ} {ends : List (List ℕ)} {start len k : ℕ}
    (h : blockOK n ends start len = true) (h₁ : start ≤ k) (h₂ : k < start + len) :
    passes n ends k = true :=
  List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨h₁, h₂⟩)

/-- Per-center form of a block: each of the `len` centers from the `start`-th passes. A module
proves this with one kernel reduction per center, which bounds the kernel's memory. -/
abbrev Checked (n : ℕ) (ends : List (List ℕ)) (start len : ℕ) : Prop :=
  ∀ j : Fin len, passes n ends (start + j.val) = true

theorem passes_of_checked {n : ℕ} {ends : List (List ℕ)} {start len k : ℕ}
    (h : Checked n ends start len) (h₁ : start ≤ k) (h₂ : k < start + len) :
    passes n ends k = true := by
  have hk := h ⟨k - start, by omega⟩
  rwa [Nat.add_sub_cancel' h₁] at hk

/-- Every center of a passing length has rows at all its edge shifts, with the shoulder
conclusions of `EdgeRows`. -/
theorem lengthRows_of_passes {n : ℕ} (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536) {ends : List (List ℕ)}
    (h : ∀ k, n - 768 + k ≤ n / 2 → passes n ends k = true) : LengthRows n := by
  intro i hi s hs hedge
  obtain ⟨hin, hab, hb, -, -⟩ := mem_centers.mp hi
  have hk := h (i - (n - 768)) (by omega)
  rw [passes, show n - 768 + (i - (n - 768)) = i by omega] at hk
  let b := n - i
  have hn : i + b = n := by dsimp [b]; omega
  change BoundaryReplay.checkEnds _ (ReplayTables.row n i) i b _ = true at hk
  rw [← hn] at hk hs hedge ⊢
  obtain ⟨c, hrow, h₁, h₂⟩ := BoundaryReplay.rows_of_checkEnds
    (congrArg CombinedDecoder.Tables.finalTents ReplayTables.decoder_eq)
    (ReplayTables.row_eq (i + b) i) (by omega) (by omega) hk s hs hedge
  exact ⟨c, hrow, fun h' => h₁ (by omega), h₂⟩

end ErdosSwarm.Erdos530Gap93.MidReplay
