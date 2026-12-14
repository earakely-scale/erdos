import ErdosSwarm

/-!
# Check: Erdős #530 three-type model, exact shift-2 tilings and the 2-torsion test

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos530/upper-block-34/three-type/CheckTwoTorsion.lean`

`ErdosSwarm/Erdos530ThreeTypeTorsion.lean` proves `X ∩ Y = ∅` and `|A ∩ Y| = 1` for every exact
shift-2 tiling (condition (T) of `EXACT_CYCLIC.md`), and Lemma 4 of `DIRECT_FACTOR.md`:
`|G[2]| ≤ |A|` when `Y` also has distinct differences.
-/

open Finset ErdosSwarm.Erdos530ThreeType

-- The three statements.
example {G : Type*} [AddCommGroup G] [DecidableEq G] {A X Y : Finset G}
    (hT : ExactTiling A X Y) : Disjoint X Y :=
  disjoint_of_exactTiling hT
example {G : Type*} [AddCommGroup G] [DecidableEq G] {A X Y : Finset G}
    (hT : ExactTiling A X Y) : (A ∩ Y).card = 1 :=
  card_inter_eq_one_of_exactTiling hT
example {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {A X Y : Finset G}
    (hT : ExactTiling A X Y) (hY : DistinctDiffs Y) :
    (univ.filter fun h : G => h + h = 0).card ≤ A.card :=
  card_two_torsion_le_of_exactTiling hT hY

-- An exact tiling: in `ZMod 3`, `A = {0}`, `X = {1}`, `Y = {0}` give the differences `1, 2, 0`.
example : ExactTiling ({0} : Finset (ZMod 3)) {1} {0} := by
  unfold ExactTiling tilingCount
  decide

-- `C₂ × C₆` has four elements of order dividing 2.
example : (univ.filter fun h : ZMod 2 × ZMod 6 => h + h = 0).card = 4 := by
  decide

-- So no system in `C₂ × C₆` with `|A| = 2` is an exact tiling with distinct differences in `Y`.
example (A X Y : Finset (ZMod 2 × ZMod 6)) (hA : A.card = 2) (hT : ExactTiling A X Y)
    (hY : DistinctDiffs Y) : False := by
  have h4 : (univ.filter fun h : ZMod 2 × ZMod 6 => h + h = 0).card = 4 := by decide
  have := card_two_torsion_le_of_exactTiling hT hY
  omega

/--
info: 'ErdosSwarm.Erdos530ThreeType.disjoint_of_exactTiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530ThreeType.disjoint_of_exactTiling
/--
info: 'ErdosSwarm.Erdos530ThreeType.card_inter_eq_one_of_exactTiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530ThreeType.card_inter_eq_one_of_exactTiling
/--
info: 'ErdosSwarm.Erdos530ThreeType.card_two_torsion_le_of_exactTiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530ThreeType.card_two_torsion_le_of_exactTiling
