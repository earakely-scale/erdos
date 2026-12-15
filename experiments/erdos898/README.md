# Erdős #898: the Erdős–Mordell inequality (FC `erdos_898`)

`ErdosSwarm/Erdos898.lean` proves FC's `erdos_898`. [Lean-checked]: the theorem. Nothing here
depends on computation outside Lean.

For `P` inside a triangle `ABC` with feet `L`, `M`, `N` of the perpendiculars from `P` on `CA`,
`BC`, `AB`: `PA + PB + PC ≥ 2 (PM + PN + PL)` (Erdős 1932, proved by Mordell). The proof is in
coordinates, with `a = BC`, `b = CA`, `c = AB`, `D` twice the signed area and
`P = αA + βB + γC` (`α, β, γ ≥ 0`):

1. Feet (`foot_dist`, `foot_weight`): Lagrange's identity gives `c · PN = γ |D|`, and likewise
   `a · PM = α |D|`, `b · PL = β |D|`.
2. Vertex inequality (`vertex_core`, `vertex`): `W = (c/b)(C - A) - (b/c)(B - A)` has `|W| = a`,
   and `|W × (P - A)| = (c/b) β|D| + (b/c) γ|D|` because the two cross products have opposite
   signs. Cauchy–Schwarz gives `c · PL + b · PN ≤ a · PA` (the reflection argument, in algebra).
3. Summing the three vertex inequalities and `t + 1/t ≥ 2` (`final`) gives the claim.

Only the closed triangle is used; the interior hypothesis enters through `interior_subset`.

    lake env lean -DwarningAsError=true experiments/erdos898/Check898.lean   # empty output
