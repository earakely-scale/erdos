import ErdosSwarm

/-!
# Checks for the fast local-row lookup

The interval masks include both physical endpoints. Overlapping intervals exercise
both choices of the largest endpoint payment, and an uncovered lane sits beside
a covered lane whose payment is zero.
-/

open ErdosSwarm.Erdos530Gap78 (forceN)
open ErdosSwarm.Erdos530Gap94.GridCheck (ones low positiveDiff)
open ErdosSwarm.Erdos530Gap94.GridSound (lane Small)
open ErdosSwarm.Erdos530Gap93.LookupAssembly

example (n a b k : ℕ) :
    lane (segMask n a b) k =
      if k < 383 ∧ 191 ≤ b + k ∧ a + k ≤ n + 191 then 2 ^ 96 - 1 else 0 :=
  lane_segMask n a b k

example {krow crow : ℕ} (rows : List (ℕ × ℕ × ℕ))
    (hk : Small 382 19 krow) (hc : Small 382 19 crow)
    (hs : ∀ s ∈ rows, Small 382 20 s.1 ∧ Small 382 20 s.2.1 ∧
      ∀ j, lane s.2.2 j = 0 ∨ lane s.2.2 j = 2 ^ 96 - 1) (j : ℕ) :
    lane (assemble (ones 383) krow crow rows) j =
      if j < 383 then
        match (rows.filterMap (maskedOpponent j)).max? with
        | none => 2 * lane krow j
        | some w => min (2 * lane krow j) (lane krow j + lane crow j - w)
      else 0 :=
  lane_assemble rows hk hc hs j

example {krow crow : ℕ} (n : ℕ) (left right : ℕ → ℕ) (segs : List (ℕ × ℕ))
    (hk : Small 382 19 krow) (hc : Small 382 19 crow)
    (hl : ∀ d ≤ 326, Small 382 20 (left d)) (hr : ∀ d ≤ 326, Small 382 20 (right d)) (j : ℕ) :
    lane (assemble (ones 383) krow crow (segs.map (segmentTables n left right))) j =
      if j < 383 then
        match (segs.filterMap (segmentOpponent n j left right)).max? with
        | none => 2 * lane krow j
        | some w => min (2 * lane krow j) (lane krow j + lane crow j - w)
      else 0 :=
  lane_assemble_segments n left right segs hk hc hl hr j

-- Compare the port with the packed expression used by sample_lookup.py.
example (lo hi : ℕ) : laneMask lo hi =
    Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 hi)) (Nat.shiftLeft 1 (Nat.mul 96 lo)) := rfl

example (n a b : ℕ) : segMask n a b =
    laneMask (Nat.sub 191 b) (Nat.min 383 (Nat.sub (Nat.add n 192) a)) := rfl

example (one x y : ℕ) :
    laneMax one x y = Nat.add y (positiveDiff one x y (2 ^ 21 - 1)) := rfl

example (one krow crow : ℕ) (segs : List (ℕ × ℕ × ℕ)) :
    assemble one krow crow segs =
      forceN (segs.foldl (fun acc s => Nat.lor acc s.2.2) 0) fun cover =>
      forceN (segs.foldl (fun acc s =>
        laneMax one acc (Nat.land (laneMax one s.1 s.2.1) s.2.2)) 0) fun worst =>
      forceN (Nat.mul 2 krow) fun k2 =>
      forceN (positiveDiff one (Nat.add krow crow) worst (2 ^ 21 - 1)) fun y =>
      forceN (Nat.sub y (positiveDiff one y k2 (2 ^ 21 - 1))) fun loc =>
        Nat.lor (Nat.land loc cover) (Nat.land k2 (Nat.xor (low 383) cover)) := rfl

-- With n=288 and [a,b]=[120,160], 191-b=31 and n+191-a=359.
example :
    let mask := segMask 288 120 160
    [30, 31, 359, 360].map (lane mask) = [0, 2 ^ 96 - 1, 2 ^ 96 - 1, 0] := by
  decide +kernel

-- The singleton shift [0,0] covers the last source lane as well as lane 191.
example :
    [190, 191, 382, 383].map (lane (segMask 288 0 0)) =
      [0, 2 ^ 96 - 1, 2 ^ 96 - 1, 0] := by
  decide +kernel

private def flat (value : ℕ) : ℕ := value * ones 383

example :
    let row := assemble (ones 383) (flat 50) (flat 8) []
    [0, 191, 382, 383].map (lane row) = [100, 100, 100, 0] := by
  decide +kernel

-- [20,40] covers lanes 151..382. [150,180] covers lanes 11..329.
-- The overlap takes 40 from the second pair, and the first pair alone takes 26.
example :
    let rows := [(flat 7, flat 26, segMask 288 20 40), (flat 40, flat 11, segMask 288 150 180)]
    let row := assemble (ones 383) (flat 50) (flat 8) rows
    [10, 11, 150, 151, 329, 330, 382, 383].map (lane row) =
      [100, 18, 18, 18, 18, 32, 32, 0] := by
  decide +kernel

-- Lane 190 has no opponent. A zero-valued opponent at 191 still selects K+C.
example :
    let row := assemble (ones 383) (flat 50) (flat 8) [(0, 0, segMask 288 0 0)]
    [190, 191].map (lane row) = [100, 58] := by
  decide +kernel

-- On adjacent covered lanes, one subtraction truncates and one entry reaches the 2K cap.
example :
    let row := assemble (ones 383) (flat 50) (flat 80) [(2 ^ 20 - 1, 0, segMask 288 0 191)]
    [0, 1].map (lane row) = [0, 100] := by
  decide +kernel

/--
info: 'ErdosSwarm.Erdos530Gap93.LookupAssembly.lane_segMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_segMask

/--
info: 'ErdosSwarm.Erdos530Gap93.LookupAssembly.lane_assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_assemble

/--
info: 'ErdosSwarm.Erdos530Gap93.LookupAssembly.lane_assemble_segments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lane_assemble_segments
