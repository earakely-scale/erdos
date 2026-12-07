import ErdosSwarm

/-!
# Check: Erdős #1069, `Erdos1069.erdos_1069.variants.lattice`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1069/lattice/CheckLattice.lean`
-/

open EuclideanGeometry

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos1069.erdos_1069.variants.lattice :=
  ErdosSwarm.Results.erdos_1069_variants_lattice

-- The same statement, written out token for token as in FC.
example (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset ℝ², s.card = m ^ 2 ∧ 2 * m ≤ (_root_.Erdos1069.richLines s m).ncard :=
  ErdosSwarm.Erdos1069.lattice m hm

-- The witness is the grid `{0, …, m-1}²` of `ErdosSwarm.Erdos588`, with `m²` points.
example (m : ℕ) :
    ((ErdosSwarm.Erdos1069.latticeFinset m : Finset ℝ²) : Set ℝ²) = ErdosSwarm.Erdos588.grid m 2 :=
  ErdosSwarm.Erdos1069.coe_latticeFinset m
example (m : ℕ) : (ErdosSwarm.Erdos1069.latticeFinset m).card = m ^ 2 :=
  ErdosSwarm.Erdos1069.latticeFinset_card m
example : (ErdosSwarm.Erdos1069.latticeFinset 3).card = 9 :=
  ErdosSwarm.Erdos1069.latticeFinset_card 3

-- Instances: the `2 × 2` grid has at least `4` lines through `2` of its points, the `3 × 3` grid
-- at least `6` lines through `3`, and the `10 × 10` grid at least `20` lines through `10`.
example : 4 ≤ (_root_.Erdos1069.richLines (ErdosSwarm.Erdos1069.latticeFinset 2) 2).ncard :=
  ErdosSwarm.Erdos1069.two_mul_le_ncard_richLines 2 le_rfl
example : 6 ≤ (_root_.Erdos1069.richLines (ErdosSwarm.Erdos1069.latticeFinset 3) 3).ncard :=
  ErdosSwarm.Erdos1069.two_mul_le_ncard_richLines 3 (by norm_num)
example : 20 ≤ (_root_.Erdos1069.richLines (ErdosSwarm.Erdos1069.latticeFinset 10) 10).ncard :=
  ErdosSwarm.Erdos1069.two_mul_le_ncard_richLines 10 (by norm_num)

#print axioms ErdosSwarm.Results.erdos_1069_variants_lattice
#print axioms ErdosSwarm.Erdos1069.lattice
#print axioms ErdosSwarm.Erdos1069.two_mul_le_ncard_richLines
