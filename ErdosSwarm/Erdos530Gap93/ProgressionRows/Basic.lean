import ErdosSwarm.Erdos530Gap93.BoundaryReplay

/-!
# Endpoint replay of whole lengths for Erdős #530

`rangeEndsOK n lo len ends` runs `BoundaryReplay.checkEnds` with the shared replay tables at the
centers `lo, …, lo + len - 1` of length `n`; center `lo + k` uses the endpoint list
`ends.getD k []`. A passing check gives `EdgeCenters.CenterRows n i` at each of those centers
that lies in `EdgeCenters.centers n`, and every center `i` of length `n` has `2 * i ≤ n`.
`lengthEndsOK n ends` is the same check at every center of `EdgeCenters.centers n` at once.
-/

namespace ErdosSwarm.Erdos530Gap93.ProgressionRows

open CombinedDecoder EdgeCenters BoundaryReplay

/-- A passing endpoint list at a center of length `n` gives the rows of that center. -/
theorem centerRows_of_checkEnds {n i : ℕ} (hi : i ∈ centers n) {ends : List ℕ}
    (h : checkEnds ReplayTables.decoder (ReplayTables.row n i) i (n - i) ends = true) :
    CenterRows n i := by
  obtain ⟨hin, harm⟩ := mem_centers.1 hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [Nat.add_sub_cancel_left] at harm h
  obtain ⟨_, hb, hn, _⟩ := harm
  intro s hs hedge
  obtain ⟨c, hc, h1, h2⟩ := rows_of_checkEnds
    (congrArg Tables.finalTents ReplayTables.decoder_eq) (ReplayTables.row_eq (i + b) i)
    hn (by omega) h s hs hedge
  exact ⟨c, hc, fun h' => h1 (by omega), h2⟩

/-- Every center `i` of length `n` has `2 * i ≤ n`. -/
theorem two_mul_le_of_mem_centers {n i : ℕ} (hi : i ∈ centers n) : 2 * i ≤ n := by
  obtain ⟨hin, hb, -⟩ := mem_centers.1 hi
  omega

/-- The endpoint replay at the centers `lo, …, lo + len - 1` of length `n`; center `lo + k` uses
`ends.getD k []`. -/
def rangeEndsOK (n lo len : ℕ) (ends : List (List ℕ)) : Bool :=
  (List.range len).all fun k =>
    checkEnds ReplayTables.decoder (ReplayTables.row n (lo + k)) (lo + k) (n - (lo + k))
      (ends.getD k [])

/-- A passing range replay gives the rows of every center of length `n` in that range. -/
theorem centerRows_of_rangeEndsOK {n lo len i : ℕ} {ends : List (List ℕ)}
    (h : rangeEndsOK n lo len ends = true) (hi : i ∈ centers n) (h₀ : lo ≤ i)
    (h₁ : i < lo + len) : CenterRows n i := by
  have hk := List.all_eq_true.1 h (i - lo) (List.mem_range.2 (by omega))
  rw [Nat.add_sub_of_le h₀] at hk
  exact centerRows_of_checkEnds hi hk

/-- The endpoint replay at every center of length `n`; center `i` uses `ends.getD i []`. -/
def lengthEndsOK (n : ℕ) (ends : List (List ℕ)) : Bool :=
  (centers n).all fun i =>
    checkEnds ReplayTables.decoder (ReplayTables.row n i) i (n - i) (ends.getD i [])

/-- A passing whole-length replay gives the rows of every center of that length. -/
theorem lengthRows_of_lengthEndsOK {n : ℕ} {ends : List (List ℕ)}
    (h : lengthEndsOK n ends = true) : LengthRows n := fun i hi =>
  centerRows_of_checkEnds hi (List.all_eq_true.1 h i hi)

end ErdosSwarm.Erdos530Gap93.ProgressionRows
