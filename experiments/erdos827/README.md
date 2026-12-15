# Erdős #827: `n 4 ≤ 9` (FC `erdos_827.variants.n_four_le`)

`ErdosSwarm/Erdos827.lean` proves FC's `erdos_827.variants.n_four_le` (Martínez and
Roldán-Pensado 2015, Theorem 1.2): every 9 points of the plane in general position contain 4
points whose four triples lie on circles of pairwise different radii. [Lean-checked]: the
theorem. Nothing here depends on computation outside Lean.

Only "no four concyclic" is used (not "no three collinear"). The proof counts:

1. `center_unique`: three distinct points lie on at most one circle (two distinct circles in the
   plane meet in at most two points).
2. `partner`: fix a pair `{a, b}` and a third point `x`. If `{x, a, b}` and `{y, a, b}` lie on
   circles of the same radius `r`, the two centres differ (else four concyclic points), and both
   are at distance `r` from `a` and from `b` (`third_center`: there are at most two such points).
   So every partner `y` of `x` lies with `a, b` on the same second circle, and two partners would
   make four concyclic points: `x` has at most one partner.
3. `card_badPairs`: at each pair `p`, the bad pairs `{x, y}` (`badPairs`) are therefore pairwise
   disjoint subsets of the 7 other points, so there are at most 3.
4. `mem_cover`: a 4-set whose triples `T ≠ T'` have the same radius is `p ∪ {c, d}` with
   `p = T ∩ T'` (2 points) and `{c, d}` a bad pair at `p`.
5. `n_four_le`: at most `C(9, 2) · 3 = 108` of the `C(9, 4) = 126` 4-sets are bad.

    lake env lean -DwarningAsError=true experiments/erdos827/Check827.lean   # empty output
