import ErdosSwarm

/-!
# Erdős #530, 93/100 lookup: the two clipped endpoint reads give the segment opponent

Imports only the library root. Restates the coverage criterion, the `Option ℕ` identity
`(segDepth n i j (a, b)).map (payNum (Nat.dist j i)) = laneRead n k (a, b)`, the center-read
identity and `entry` through the lane reads. Replays both clipping regressions (688 at
`n = 288, i = 100, j = 65, [0, 36]` and 835 at `n = 768, i = 0, j = 120, [647, 649]`), wholly
missing segments on either side, cases where the cap at `326` applies on the left, on the
right and on both sides, and the boundary lanes `k = 191 - b`, `k = n + 191 - a`, `k = 0` and
`k = 382`.
-/

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.SegmentRow
  ErdosSwarm.Erdos530Gap93.SegmentReads

/- ## The general statements -/

example {n i j k a b : ℕ} (hjk : j + 191 = i + k) :
    (segDepth n i j (a, b)).isSome ↔ 191 ≤ b + k ∧ a + k ≤ n + 191 :=
  segDepth_isSome_iff hjk

example {n i j k a b : ℕ} (hk : k < 383) (hjk : j + 191 = i + k) (hbn : b ≤ n) :
    (segDepth n i j (a, b)).map (payNum (Nat.dist j i)) =
      if 191 ≤ b + k ∧ a + k ≤ n + 191 then
        some (max (payNum (Nat.dist k 191) (min 135 (min a 326 + k - 191)))
          (payNum (Nat.dist k 191) (min 135 (min (n - b) 326 + 191 - k))))
      else none :=
  segDepth_map_payNum hk hjk hbn

example {n i j k : ℕ} (hjk : j + 191 = i + k) :
    payNum (Nat.dist k 191) (min 135 (min i (n - i))) = payNum (Nat.dist j i) (min i (n - i)) :=
  centerRead_eq hjk

example {n i j k : ℕ} {segs : List (ℕ × ℕ)} (hk : k < 383) (hjk : j + 191 = i + k)
    (hsegs : ∀ s ∈ segs, s.2 ≤ n) :
    opponents n i j segs = segs.filterMap (laneRead n k) :=
  opponents_eq hk hjk hsegs

example {n i j k : ℕ} {segs : List (ℕ × ℕ)} (hk : k < 383) (hjk : j + 191 = i + k)
    (hsegs : ∀ s ∈ segs, s.2 ≤ n) :
    entry n i segs j =
      match (segs.filterMap (laneRead n k)).max? with
      | none => 2 * height (Nat.dist k 191)
      | some w => min (2 * height (Nat.dist k 191))
          (height (Nat.dist k 191) + centerRead n i k - w) :=
  entry_eq_lookup hk hjk hsegs

/- ## Regressions -/

-- 688: lane `k = 65 + 191 - 100 = 156`, radius 35. Left read `PAY[35][0] = 3005` (index
-- `0 + 156 - 191`, truncated to 0); right read `PAY[35][135]` (index `min 252 326 + 35`).
example : (segDepth 288 100 65 (0, 36)).map (payNum (Nat.dist 65 100)) =
    laneRead 288 156 (0, 36) :=
  segDepth_map_payNum (by norm_num) (by norm_num) (by norm_num)
example : leftRead 156 0 = 3005 := by decide +kernel
example : rightRead 288 156 36 = payNum 35 135 := by decide +kernel
example : laneRead 288 156 (0, 36) = some 3005 := by decide +kernel
example : (segDepth 288 100 65 (0, 36)).map (payNum (Nat.dist 65 100)) = some 3005 := by
  decide +kernel
example : centerRead 288 100 156 = 166 := by decide +kernel
example : entry 288 100 [(0, 36)] 65 = 688 := by
  rw [entry_eq_lookup (k := 156) (by norm_num) (by norm_num) (by simp)]
  decide +kernel

-- 835: lane `k = 120 + 191 - 0 = 311`, radius 120. The left index is capped,
-- `min 647 326 + 311 - 191 = 446`, clipped to 135; the right index `119 + 191 - 311` truncates
-- to 0, so the opponent is `PAY[120][0]`, the full height, and the entry is `2·835 - 835`.
example : (segDepth 768 0 120 (647, 649)).map (payNum (Nat.dist 120 0)) =
    laneRead 768 311 (647, 649) :=
  segDepth_map_payNum (by norm_num) (by norm_num) (by norm_num)
example : leftRead 311 647 = payNum 120 135 := by decide +kernel
example : rightRead 768 311 649 = payNum 120 0 := by decide +kernel
example : laneRead 768 311 (647, 649) = some (payNum 120 0) := by decide +kernel
example : (segDepth 768 0 120 (647, 649)).map (payNum (Nat.dist 120 0)) =
    some (payNum 120 0) := by decide +kernel
example : entry 768 0 [(647, 649)] 120 = 835 := by
  rw [entry_eq_lookup (k := 311) (by norm_num) (by norm_num) (by simp)]
  decide +kernel

/- ## Wholly missing segments -/

-- `[0, 50]` at `n = 288, i = 100, j = 0` (lane 91): `50 + 91 < 191`, images `[-100, -50]`.
example : laneRead 288 91 (0, 50) = none := by decide +kernel
example : (segDepth 288 100 0 (0, 50)).map (payNum (Nat.dist 0 100)) = none := by decide +kernel
example : entry 288 100 [(0, 50)] 0 = 2 * height 100 := by
  rw [entry_eq_lookup (k := 91) (by norm_num) (by norm_num) (by simp)]
  decide +kernel
-- `[200, 288]` at `n = 288, i = 0, j = 150` (lane 341): `200 + 341 > 288 + 191`.
example : laneRead 288 341 (200, 288) = none := by decide +kernel
example : (segDepth 288 0 150 (200, 288)).map (payNum (Nat.dist 150 0)) = none := by
  decide +kernel

/- ## The cap at 326 -/

-- Both caps: `n = 768, i = j = 300` (lane 191, radius 0), `[400, 420]`, so `a = 400 > 326` and
-- `n - b = 348 > 326`. Both reads are `PAY[0][135]`, as is the true depth `min 400 348`.
example : leftRead 191 400 = payNum 0 135 := by decide +kernel
example : rightRead 768 191 420 = payNum 0 135 := by decide +kernel
example : segDepth 768 300 300 (400, 420) = some 135 := by decide +kernel
example : (segDepth 768 300 300 (400, 420)).map (payNum (Nat.dist 300 300)) =
    laneRead 768 191 (400, 420) := by decide +kernel
-- Right cap at the last lane: `n = 768, i = 0, j = 191` (lane 382), `[0, 10]`: the right index
-- `min 758 326 + 191 - 382 = 135` is the smallest value the cap allows on lane 382.
example : rightRead 768 382 10 = payNum 191 135 := by decide +kernel
example : (segDepth 768 0 191 (0, 10)).map (payNum (Nat.dist 191 0)) =
    laneRead 768 382 (0, 10) := by decide +kernel
-- Left cap at lane 0: `n = 768, i = 191, j = 0`, `[400, 420]`: `min 400 326 + 0 - 191 = 135`.
example : leftRead 0 400 = payNum 191 135 := by decide +kernel
example : (segDepth 768 191 0 (400, 420)).map (payNum (Nat.dist 0 191)) =
    laneRead 768 0 (400, 420) := by decide +kernel

/- ## Boundary lanes -/

-- `n = 288, i = 100`, `[20, 30]`: lane `191 - 30 = 161` is the first covered lane
-- (image end `0`), lane 160 misses; lane `288 + 191 - 20 = 459` would be the last, beyond 382.
example : laneRead 288 161 (20, 30) = some (max (leftRead 161 20) (rightRead 288 161 30)) := by
  decide +kernel
example : laneRead 288 160 (20, 30) = none := by decide +kernel
example : (segDepth 288 100 70 (20, 30)).map (payNum (Nat.dist 70 100)) =
    laneRead 288 161 (20, 30) := by decide +kernel
example : (segDepth 288 100 69 (20, 30)).map (payNum (Nat.dist 69 100)) = none := by
  decide +kernel
-- `n = 300, i = 250`, `[250, 260]`: lane `300 + 191 - 250 = 241` is the last covered lane
-- (node `j = 300`, image start `250 + 50 = n`), lane 242 misses.
example : laneRead 300 241 (250, 260) = some (max (leftRead 241 250) (rightRead 300 241 260)) := by
  decide +kernel
example : laneRead 300 242 (250, 260) = none := by decide +kernel
example : (segDepth 300 250 300 (250, 260)).map (payNum (Nat.dist 300 250)) =
    laneRead 300 241 (250, 260) := by decide +kernel
example : (segDepth 300 250 301 (250, 260)).map (payNum (Nat.dist 301 250)) = none := by
  decide +kernel

/- ## Axioms -/

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentReads.segDepth_map_payNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segDepth_map_payNum

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentReads.entry_eq_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_eq_lookup

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentReads.centerRead_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms centerRead_eq

/-- info: 'ErdosSwarm.Erdos530Gap93.SegmentReads.segDepth_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segDepth_isSome_iff
