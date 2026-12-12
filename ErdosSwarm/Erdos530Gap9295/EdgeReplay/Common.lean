import ErdosSwarm.Erdos530Gap93.ReplayTables
import ErdosSwarm.Erdos530Gap9295.EdgeCenters
import ErdosSwarm.Erdos530Gap9295.Soundness

/-!
# Shared endpoint replay of the plan-9295 edge rows (Erdős #530)

The centers of a length `300 ≤ n ≤ 1536` are consecutive: `n − 768, …, n / 2` at an even
length (from `0` below `768`), and the single capped center `n − 768` at an odd length.
One committed file per length, `experiments/erdos530/plan-9295/edge-ends/<n>.txt`, has one
line `i:e₁,…,eₖ` per center `i`, in order, with the inclusive right endpoints of a partition
of the edge-shift indices `0, …, min n 654` of `EdgeCover.shiftCount` (so `eₖ = min n 654`).
`readEnds` parses it.

`rangeEndsOK n lo len ends` runs `checkEnds9295` (accepted G1a″, `Soundness.lean`) with the
cached lookup rows and five-tent decoder of Gap93's `ReplayTables` at the centers
`lo, …, lo + len − 1`; center `lo + k` uses `ends.getD k []`. A pass gives
`EdgeCenters.CenterRows n i`, rows and shoulders included, through `rows_of_checkEnds9295`.
`lengthRows_of_blocks` assembles blocks of `B` consecutive centers into
`EdgeCenters.LengthRows n`.
-/

namespace ErdosSwarm.Erdos530Gap9295.EdgeReplay

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.CombinedDecoder
open ErdosSwarm.Erdos530Gap9295.EdgeCenters

/-- The first center of length `n`: `n − 768` (truncated at `0`). -/
def firstCenter (n : ℕ) : ℕ := n - 768

/-- Read one length's endpoint file. Line `k` is `i:e₁,…,eₖ` with `i = lo + k`, the right
endpoints of center `i`, ending at the last edge-shift index `min n 654`. -/
def readEnds (n lo : ℕ) (source : String) : Option (List (List ℕ)) := do
  let mut blocks : Array (List ℕ) := #[]
  for line in source.trimAsciiEnd.toString.splitOn "\n" do
    let [head, body] := line.splitOn ":" | none
    let some i := head.toNat? | none
    guard (i = lo + blocks.size)
    let ends ← (body.splitOn ",").mapM String.toNat?
    guard (ends.getLast? = some (min n 654))
    blocks := blocks.push ends
  return blocks.toList

/-- A passing endpoint list at a center of length `n` gives the rows of that center. -/
theorem centerRows_of_checkEnds {n i : ℕ} (hi : i ∈ centers n) {ends : List ℕ}
    (h : checkEnds9295 ReplayTables.decoder (ReplayTables.row n i) i (n - i) ends = true) :
    CenterRows n i := by
  obtain ⟨hin, harm⟩ := mem_centers.1 hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [Nat.add_sub_cancel_left] at harm h
  obtain ⟨_, hb, hn, _⟩ := harm
  intro s hs hedge
  obtain ⟨c, hc, h1, h2⟩ := rows_of_checkEnds9295
    (congrArg Tables.finalTents ReplayTables.decoder_eq) (ReplayTables.row_eq (i + b) i)
    hn (by omega) h s hs hedge
  exact ⟨c, hc, fun h' => h1 (by omega), h2⟩

/-- Every center `i` of length `n` lies in `[n − 768, n / 2]`. -/
theorem bounds_of_mem_centers {n i : ℕ} (hi : i ∈ centers n) :
    firstCenter n ≤ i ∧ 2 * i ≤ n := by
  obtain ⟨hin, hab, hb, -⟩ := mem_centers.1 hi
  unfold firstCenter; omega

/-- The endpoint replay at the centers `lo, …, lo + len − 1` of length `n`; center `lo + k`
uses `ends.getD k []`. Indices past `n / 2` are not centers and are skipped, so the last
block of a length may run past its last center. -/
def rangeEndsOK (n lo len : ℕ) (ends : List (List ℕ)) : Bool :=
  (List.range len).all fun k =>
    decide (n < 2 * (lo + k)) ||
      checkEnds9295 ReplayTables.decoder (ReplayTables.row n (lo + k)) (lo + k) (n - (lo + k))
        (ends.getD k [])

/-- A block passes if each of its centers passes alone (one kernel check per center). -/
theorem rangeEndsOK_of_single {n lo len : ℕ} {ends : List (List ℕ)}
    (h : ∀ k : Fin len, rangeEndsOK n (lo + k.val) 1 (ends.drop k.val) = true) :
    rangeEndsOK n lo len ends = true := by
  unfold rangeEndsOK at h ⊢
  refine List.all_eq_true.2 fun k hk => ?_
  have hk' := List.mem_range.1 hk
  have := h ⟨k, hk'⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this

/-- A passing range replay gives the rows of every center of length `n` in that range. -/
theorem centerRows_of_rangeEndsOK {n lo len i : ℕ} {ends : List (List ℕ)}
    (h : rangeEndsOK n lo len ends = true) (hi : i ∈ centers n) (h₀ : lo ≤ i)
    (h₁ : i < lo + len) : CenterRows n i := by
  have hk := List.all_eq_true.1 h (i - lo) (List.mem_range.2 (by omega))
  rw [Nat.add_sub_of_le h₀] at hk
  have h₂ := (bounds_of_mem_centers hi).2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
  exact centerRows_of_checkEnds hi (hk.resolve_left (by omega))

/-- Blocks of `B` consecutive centers from `firstCenter n`, block `j` replaying
`ends.drop (B * j)`, give the rows of every center once they reach past `n / 2`. -/
theorem lengthRows_of_blocks {n B m : ℕ} {ends : List (List ℕ)} (hB : 0 < B)
    (hm : n < 2 * (firstCenter n + B * m))
    (h : ∀ j : Fin m,
      rangeEndsOK n (firstCenter n + B * j.val) B (ends.drop (B * j.val)) = true) :
    LengthRows n := by
  intro i hi
  obtain ⟨h₀, h₂⟩ := bounds_of_mem_centers hi
  have hlt : i - firstCenter n < B * m := by omega
  have hj : (i - firstCenter n) / B < m :=
    (Nat.div_lt_iff_lt_mul hB).2 (by rw [Nat.mul_comm]; exact hlt)
  have hdm := Nat.div_add_mod (i - firstCenter n) B
  have hr := Nat.mod_lt (i - firstCenter n) hB
  refine centerRows_of_rangeEndsOK (h ⟨_, hj⟩) hi ?_ ?_ <;> dsimp only <;> omega

end ErdosSwarm.Erdos530Gap9295.EdgeReplay
