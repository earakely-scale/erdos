import ErdosSwarm

/-!
# Fixture: Erdős #261 for every `0 < n ≤ 10000`

Imports only the library root. Restates `le_10000`, `good_of_walk`, `prop_of_good` and
`run_sound` token for token, checks the Results statement against Formal Conjectures, replays the
`n = 4` certificate (`4/16 = 5/32 + 6/64`), a rejected walk and two stack-checker runs, and pins
the axioms.
-/

open ErdosSwarm.Erdos261Walk

example {n : ℕ} (hn_pos : 0 < n) (hn : n ≤ 10000) : _root_.Erdos261.Erdos261Prop n :=
  le_10000 hn_pos hn

example {k p U m q V : ℕ} (h : walk k p U m = some (q, V)) (hg : Good q V) :
    Good p U :=
  good_of_walk h hg

example {n : ℕ} (hn : 2 ≤ n) (h : Good n n) : _root_.Erdos261.Erdos261Prop n :=
  prop_of_good hn h

example {segs : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {st : List (ℕ × ℕ)} {M : ℕ}
    {st' : List (ℕ × ℕ)} {M' : ℕ} (h : run st M segs = some (st', M')) (hi : Inv st M) :
    Inv st' M' :=
  run_sound h hi

/-- The stack checker accepts the `n = 4` segment, pushes `(4, 4)` and sets bit `4`. -/
example : run [] 0 [(0, 4, 4, 2, 3)] = some ([(4, 4)], 16) := by decide +kernel

/-- A segment from `(5, 5)` that stops at `(6, 10)`, not on top of the stack, is rejected. -/
example : run [] 0 [(0, 4, 4, 2, 3), (0, 5, 5, 1, 0)] = none := by decide +kernel

example : type_of% @Erdos261.erdos_261.variants.le_10000 :=
  ErdosSwarm.Results.erdos_261_variants_le_10000

/-- `n = 4`: take `5` and `6`. -/
example : walk 2 4 4 3 = some (6, 0) := by decide +kernel

example : Good 4 4 := good_of_walk_zero (by decide +kernel : walk 2 4 4 3 = some (6, 0))

/-- Taking `5` from remainder `0` would go negative, so the walk fails. -/
example : walk 1 4 0 1 = none := by decide +kernel

/-- info: 'ErdosSwarm.Erdos261Walk.le_10000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_10000

/-- info: 'ErdosSwarm.Erdos261Walk.good_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_of_walk

/-- info: 'ErdosSwarm.Erdos261Walk.prop_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_of_good

/-- info: 'ErdosSwarm.Erdos261Walk.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_sound
