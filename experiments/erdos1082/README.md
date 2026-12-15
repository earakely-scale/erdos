# Erdős #1082 (ii): eight points with three distances from each (FC `parts.ii`)

`ErdosSwarm/Erdos1082.lean` proves FC's `erdos_1082.parts.ii` with Harborth's eight points. FC
credits this counterexample to Harborth. [Lean-checked]: the theorem. Nothing here depends on
computation outside Lean.

Witness: the square `(±2, 0), (0, ±2)` together with the turned square `(±c, ±c)`, `c = 1 + √3`.
Every coordinate is `a + b√3` with integers `a, b`, so the checks are integer tables:

* squared distances `UZ + VZ·√3`. From a point of the first square they take the three values
  `8, 16, 16 + 8√3`. From a point of the second square they take `8, 16 + 8√3, 32 + 16√3`.
  Since `⌊8/2⌋ = 4 > 3`, no point has `⌊|A|/2⌋` distinct distances;
* cross products `CU + CV·√3` of distinct triples. These are never zero, because
  `CU² ≠ 3·CV²` (√3 is irrational), so no three points are collinear;
* distinct indices give distinct points by the same `a² ≠ 3b²` test on a coordinate difference.

Lean checks each table with `decide +kernel` (module ~10 s).

    python3 -I experiments/erdos1082/verify.py     # independent exact check in Z[√3]
    lake env lean -DwarningAsError=true experiments/erdos1082/Check1082.lean   # empty output
