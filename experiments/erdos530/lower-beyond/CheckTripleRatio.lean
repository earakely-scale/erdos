import ErdosSwarm

/-!
# Check: Erdős #530, the three-point cell ratio `P/h³ ≥ 25/27`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos530/lower-beyond/CheckTripleRatio.lean`

Formula (1) and the lower half of (3) of `experiments/erdos530/lower-beyond/NOTES.md`.
-/

open ErdosSwarm.Erdos530TripleCell

-- The ratio of formula (1), restated.
example (x y : ℝ) : tripleRatio x y =
    1 + (if Int.fract x + Int.fract y ≤ 1 then
          Int.fract x * Int.fract y * (1 - Int.fract x - Int.fract y)
        else -((1 - Int.fract x) * (1 - Int.fract y) * (Int.fract x + Int.fract y - 1))) /
      (x * y * (x + y)) := rfl

-- 1. The deficit is at most `(2/27)·xy(x+y)`.
example {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : 1 < Int.fract x + Int.fract y) :
    (1 - Int.fract x) * (1 - Int.fract y) * (Int.fract x + Int.fract y - 1) ≤
      2 / 27 * (x * y * (x + y)) :=
  triple_deficit_le hx hy h1

-- 2. `P ≥ (25/27)h³`.
example {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 25 / 27 ≤ tripleRatio x y :=
  tripleRatio_ge hx hy

-- 3. Equality at `x = y = 3/5`.
example : tripleRatio (3 / 5) (3 / 5) = 25 / 27 := tripleRatio_three_fifths

-- The note's example `0, 3, 7` at `h = 1/6`: `x = 3/6 = 1/2`, `y = 4/6 = 2/3`, ratio `13/14`
-- (so `P = (13/14)·(1/6)³ = 13/3024`).
example : tripleRatio (1 / 2) (2 / 3) = 13 / 14 := by
  have h1 : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Int.fract (2 / 3 : ℝ) = 2 / 3 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [tripleRatio, h1, h2, if_neg (by norm_num)]
  norm_num

example : (13 / 14 : ℝ) * (1 / 6) ^ 3 = 13 / 3024 := by norm_num

/--
info: 'ErdosSwarm.Erdos530TripleCell.tripleRatio_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tripleRatio_ge

/--
info: 'ErdosSwarm.Erdos530TripleCell.triple_deficit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms triple_deficit_le

/--
info: 'ErdosSwarm.Erdos530TripleCell.tripleRatio_three_fifths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tripleRatio_three_fifths
