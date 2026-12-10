import ErdosSwarm

/-!
# Packed subtraction checks for the Erdős #530 row decoders

The examples exercise the public lane formulas and evaluate the packed
operation at adjacent lanes and at the two extreme mask widths.
-/

open ErdosSwarm.Erdos530Gap94.GridCheck (ones place positiveDiff)
open ErdosSwarm.Erdos530Gap94.GridSound (lane lane_positiveDiff lane_positiveDiff_mod)

example {N x y b : ℕ} (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (hxl : ∀ k < N, lane x k < 2 ^ 95) (hyl : ∀ k < N, lane y k < 2 ^ 95)
    (hb : b ≤ 95) (j : ℕ) :
    lane (positiveDiff (ones N) x y (2 ^ b - 1)) j =
      if j < N then (lane x j - lane y j) % 2 ^ b else 0 :=
  lane_positiveDiff_mod hx hy hxl hyl hb j

example {N x y b : ℕ} (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (hxl : ∀ k < N, lane x k < 2 ^ 95) (hyl : ∀ k < N, lane y k < 2 ^ 95)
    (hb : b ≤ 95) (hfit : ∀ k < N, lane x k - lane y k < 2 ^ b) :
    (∀ j < N, lane (positiveDiff (ones N) x y (2 ^ b - 1)) j = lane x j - lane y j) ∧
    (∀ j ≥ N, lane (positiveDiff (ones N) x y (2 ^ b - 1)) j = 0) := by
  constructor
  · intro j hj
    simpa only [if_pos hj] using lane_positiveDiff hx hy hxl hyl hb hfit j
  · intro j hj
    simpa only [if_neg (Nat.not_lt_of_ge hj)] using lane_positiveDiff hx hy hxl hyl hb hfit j

-- Low to high, the lanes underflow, attain the mask maximum, compare equal,
-- and exceed the mask with a positive difference of 10. Lane 4 is exterior.
example :
    let x := 1 + place 10 1 + place 9 2 + place 12 3
    let y := 8 + place 3 1 + place 9 2 + place 2 3
    let diff := positiveDiff (ones 4) x y (2 ^ 3 - 1)
    [0, 1, 2, 3, 4].map (lane diff) = [0, 7, 0, 2, 0] := by
  decide +kernel

-- The largest permitted input difference survives all 95 output bits.
example :
    let top := 2 ^ 95 - 1
    positiveDiff (ones 2) (place top 1) top top = place top 1 := by
  decide +kernel

example (N x y : ℕ) : positiveDiff (ones N) x y (2 ^ 0 - 1) = 0 := by
  simp [positiveDiff, ErdosSwarm.Erdos530Gap78.forceN_eq]

example (b : ℕ) : positiveDiff (ones 0) 0 0 (2 ^ b - 1) = 0 := by
  rw [show ones 0 = 0 by decide +kernel]
  simp [positiveDiff, ErdosSwarm.Erdos530Gap78.forceN_eq]

/--
info: 'ErdosSwarm.Erdos530Gap94.GridSound.lane_positiveDiff_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_positiveDiff_mod

/--
info: 'ErdosSwarm.Erdos530Gap94.GridSound.lane_positiveDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lane_positiveDiff
