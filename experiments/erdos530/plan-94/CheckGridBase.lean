import ErdosSwarm

/-! Root-import checks for brief G1c: the kernel replay of the finite blocks and `base_rows`. -/

open ErdosSwarm.Erdos530Gap94

-- G1c: the exact `Plan.lean` statement, through `import ErdosSwarm`.
/-- G1. The finite replay and its coverage, including off-stride stretching bases. -/
example : BaseRows := base_rows

-- With G3 `stretch_rows` and G2 `row_of_integer`, every row of `AllRows` follows.
example : AllRows := stretch_rows base_rows @row_of_integer

/-- info: 'ErdosSwarm.Erdos530Gap94.base_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms base_rows
