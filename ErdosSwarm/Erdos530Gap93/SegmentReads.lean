import ErdosSwarm.Erdos530Gap93.SegmentRow

/-!
# The two clipped endpoint table reads give the scalar segment opponent

The geometric half of the fast 383-lane lookup of the 93/100 certificate for Erdős #530
(`experiments/erdos530/plan-93/sample_lookup.py`, `assemble` and `assemble_py`), independent
of the 96-bit packing.

Lane `k < 383` holds the node `j` with `j + 191 = i + k` (offset `k - 191`, radius
`r = Nat.dist k 191 = Nat.dist j i`). For a shift segment `[a, b]` with `b ≤ n`, the lookup
reads two stored table rows. The left row `L(min a 326)` has lane `k` equal to
`payNum r (min 135 (min a 326 + k - 191))` (`leftRead`), and the right row `R(min (n-b) 326)`
has lane `k` equal to `payNum r (min 135 (min (n-b) 326 + 191 - k))` (`rightRead`), all in
natural (truncated) arithmetic. The segment covers lane `k` iff `191 ≤ b + k` and
`a + k ≤ n + 191` (the lanes of `segMask n a b`).

Main theorem `segDepth_map_payNum`: the scalar opponent of `SegmentRow`, as an `Option ℕ`, is
`laneRead`, the larger of the two reads on coverage and `none` otherwise:
`(segDepth n i j (a, b)).map (payNum (Nat.dist j i)) = laneRead n k (a, b)`.
The proof splits the clipped depth `min 135 (min lo hi)` into its two ends, uses that the cap
at `326` never changes a clipped depth (`k < 383`), and turns the minimum into a maximum by
`payNum_antitone`.

Also: the clipped center read `payNum r (min 135 (min i (n - i)))` is the center term of
`SegmentRow.entry` (`centerRead_eq`), and `entry_eq_lookup` writes `entry` with the lane
reads only.
-/

namespace ErdosSwarm.Erdos530Gap93.SegmentReads

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.SegmentRow

/-- Lane `k` of the stored left row `L(min a 326)`. -/
def leftRead (k a : ℕ) : ℕ := payNum (Nat.dist k 191) (min 135 (min a 326 + k - 191))

/-- Lane `k` of the stored right row `R(min (n - b) 326)`. -/
def rightRead (n k b : ℕ) : ℕ := payNum (Nat.dist k 191) (min 135 (min (n - b) 326 + 191 - k))

/-- Lane `k` of the stored center row `C(min 135 (min i (n - i)))`. -/
def centerRead (n i k : ℕ) : ℕ := payNum (Nat.dist k 191) (min 135 (min i (n - i)))

/-- The lookup's opponent of the segment `seg = [a, b]` at lane `k`: the larger of the two
endpoint reads if the segment covers the lane, else `none`. -/
def laneRead (n k : ℕ) (seg : ℕ × ℕ) : Option ℕ :=
  if 191 ≤ seg.2 + k ∧ seg.1 + k ≤ n + 191 then
    some (max (leftRead k seg.1) (rightRead n k seg.2))
  else none

/-- The radius of lane `k` is the radius of its node. -/
theorem dist_eq {i j k : ℕ} (hjk : j + 191 = i + k) : Nat.dist j i = Nat.dist k 191 := by
  unfold Nat.dist; omega

/-- Coverage: the image interval of `[a, b]` meets `[0, n]` exactly on the lanes
`191 ≤ b + k ∧ a + k ≤ n + 191`. -/
theorem segDepth_isSome_iff {n i j k a b : ℕ} (hjk : j + 191 = i + k) :
    (segDepth n i j (a, b)).isSome ↔ 191 ≤ b + k ∧ a + k ≤ n + 191 := by
  unfold segDepth
  dsimp only
  split_ifs with h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega
  · simp only [Option.isSome_some, true_iff]
    omega

/-- The clipped segment depth through the two capped endpoint indices. -/
theorem segDepth_eq {n i j k a b : ℕ} (hk : k < 383) (hjk : j + 191 = i + k) (hbn : b ≤ n) :
    segDepth n i j (a, b) =
      if 191 ≤ b + k ∧ a + k ≤ n + 191 then
        some (min (min 135 (min a 326 + k - 191)) (min 135 (min (n - b) 326 + 191 - k)))
      else none := by
  unfold segDepth
  dsimp only
  by_cases hc : 191 ≤ b + k ∧ a + k ≤ n + 191
  · rw [if_neg (by omega), if_pos hc]
    refine congrArg some ?_
    omega
  · rw [if_pos (by omega), if_neg hc]

/-- The main theorem: the scalar opponent of the segment is the lookup's lane read, the larger
of the two capped endpoint table reads on coverage and `none` otherwise. -/
theorem segDepth_map_payNum {n i j k a b : ℕ} (hk : k < 383) (hjk : j + 191 = i + k)
    (hbn : b ≤ n) :
    (segDepth n i j (a, b)).map (payNum (Nat.dist j i)) = laneRead n k (a, b) := by
  rw [segDepth_eq hk hjk hbn, dist_eq hjk, laneRead]
  dsimp only
  split_ifs
  · rw [Option.map_some, (payNum_antitone _).map_min]; rfl
  · rfl

/-- The opponents of `SegmentRow` are the lane reads of the covering segments. -/
theorem opponents_eq {n i j k : ℕ} {segs : List (ℕ × ℕ)} (hk : k < 383)
    (hjk : j + 191 = i + k) (hsegs : ∀ s ∈ segs, s.2 ≤ n) :
    opponents n i j segs = segs.filterMap (laneRead n k) := by
  unfold opponents
  rw [List.map_filterMap]
  refine List.filterMap_congr fun s hs => ?_
  exact segDepth_map_payNum hk hjk (hsegs s hs)

/-- The clip of the depth to `135` does not change a table entry. -/
theorem payNum_min_135 (r t : ℕ) : payNum r (min 135 t) = payNum r t := by
  have h : min (min 135 t) 135 = min t 135 := by omega
  simp only [payNum, h]

/-- The clipped center read is the center term of `SegmentRow.entry`. -/
theorem centerRead_eq {n i j k : ℕ} (hjk : j + 191 = i + k) :
    centerRead n i k = payNum (Nat.dist j i) (min i (n - i)) := by
  rw [centerRead, payNum_min_135, dist_eq hjk]

/-- `SegmentRow.entry` through the lane reads only: `2h` if no segment covers lane `k`, else
`min(2h, h + C - w)` with `w` the largest lane read and `C` the center read. -/
theorem entry_eq_lookup {n i j k : ℕ} {segs : List (ℕ × ℕ)} (hk : k < 383)
    (hjk : j + 191 = i + k) (hsegs : ∀ s ∈ segs, s.2 ≤ n) :
    entry n i segs j =
      match (segs.filterMap (laneRead n k)).max? with
      | none => 2 * height (Nat.dist k 191)
      | some w => min (2 * height (Nat.dist k 191))
          (height (Nat.dist k 191) + centerRead n i k - w) := by
  rw [entry, opponents_eq hk hjk hsegs, centerRead_eq hjk, dist_eq hjk]
  rfl

end ErdosSwarm.Erdos530Gap93.SegmentReads
