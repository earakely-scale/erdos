# Erdős #209: four lines with no Gallai triangle (FC `erdos_209`)

`ErdosSwarm/Erdos209.lean` proves FC's `erdos_209`. [Lean-checked]: the theorem. Nothing here
depends on computation outside Lean.

FC states the negation of "for every `d ≥ 4`, every family of `d` pairwise non-parallel lines with
no point on four of them has a Gallai triangle", so one family suffices. The proof uses `d = 4`:
the lines `y = 0`, `x = 0`, `y = x` through the origin, and `2x + y = 4` through `(1, 2)` and
`(2, 0)`. Any three of the four lines include two through the origin. Those two meet only at the
origin, which is on three lines, so no three lines form a Gallai triangle. This is a degenerate
instance. It does not give a family for every `d ≥ 4` (Füredi–Palásti for `9 ∤ d`, Escudero for
all `d ≥ 4`), which FC's statement does not ask for.

In Lean, membership in `line[ℝ, p, q]` becomes a vanishing cross product, and parallel lines have
proportional directions, so every check is a linear identity over `ℝ` (module ~10 s).

    python3 -I experiments/erdos209/verify.py     # independent exact check in Fractions
    lake env lean -DwarningAsError=true experiments/erdos209/Check209.lean   # empty output
