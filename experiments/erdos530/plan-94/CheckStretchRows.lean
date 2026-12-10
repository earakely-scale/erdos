import ErdosSwarm

/-! Root-import checks for brief G3, stretching the base rows to every row. -/

open Finset ErdosSwarm.Erdos530Gap94 ErdosSwarm.Erdos530Gap94.Stretch

-- The exact Plan.lean statement.
example (_hb : BaseRows) (_hd : type_of% @row_of_integer) : AllRows :=
  stretch_rows _hb _hd

-- With the accepted G2 decoder, only the finite base rows remain as a hypothesis.
example (hb : BaseRows) : AllRows := stretch_rows hb @row_of_integer

-- The conclusion written out.
example (hb : BaseRows) (n i : ℕ) (hn : 320 ≤ n) (h4 : 4 ∣ n) (hi : 2 * i ≤ n) :
    ∃ c : Nodes n → ℝ, RowOK n i c :=
  stretch_rows hb @row_of_integer n i hn h4 hi

-- The insertion identities: inserting `h` units at a unit window adds `h` to the energy.
example {n p h : ℕ} (c : Nodes n → ℝ) (hp : p ≤ n) (hf : UnitNear (ext c) p) :
    ∑ j, stretch p h c j * pot (stretch p h c) j = (∑ j, c j * pot c j) + h :=
  energy_stretch c hp hf

-- One insertion right of the center, at a shoulder, keeps both charge tests.
example {n i p h : ℕ} {c : Nodes n → ℝ} (hrow : RowOK n i c) (hs : Shoulder i p c)
    (hp1 : i + 186 ≤ p) (hp2 : p + 186 ≤ n) (hn : 536 ≤ n + h) :
    RowOK (n + h) i (stretch p h c) :=
  rowOK_stretch_right hrow hs hp1 hp2 hn

-- One insertion left of the center moves the center with the downstream nodes.
example {n i p h : ℕ} {c : Nodes n → ℝ} (hrow : RowOK n i c) (hs : Shoulder i p c)
    (hp0 : 185 ≤ p) (hp1 : p + 186 ≤ i) (hi : i ≤ n) (hn : 536 ≤ n + h) :
    RowOK (n + h) (i + h) (stretch p h c) :=
  rowOK_stretch_left hrow hs hp0 hp1 hi hn

/-- info: 'ErdosSwarm.Erdos530Gap94.stretch_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stretch_rows

/-- info: 'ErdosSwarm.Erdos530Gap94.Stretch.rowOK_stretch_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rowOK_stretch_left
