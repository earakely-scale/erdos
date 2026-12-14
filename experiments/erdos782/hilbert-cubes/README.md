# Erdős #782 (ii): Hilbert cubes in the squares, dimensions 3 and 4

FC's `Erdos782.erdos_782.parts.ii` (open) asks for a Hilbert cube
`a + {0, b₁} + ⋯ + {0, b_d}` with every `b_i ≠ 0` and every point a square, for every `d`.

## Lean-checked

`ErdosSwarm/Erdos782HilbertCubes.lean` proves the statement for every `d ≤ 3`
(`erdos_782_parts_ii_le_three`). The witness is

    4 + {0, 4485} + {0, 7392} + {0, 20160}
      = {2², 67², 86², 142², 109², 157², 166², 179²}.

The generators are distinct and positive and `a₀ = 4 ≥ 0`, as in FC's
`variants.dietmann_elsholtz`. `exists_hilbertCube_le_three` records these side conditions.
Fixture: `CheckHilbertCubes.lean` (axioms pinned to `propext`, `Classical.choice`, `Quot.sound`).

Bremner, Elsholtz and Ulas (arXiv:2604.05459) prove that there are infinitely many cubes of
dimension 3. The witness here came from the search below.

## Computation (not Lean-checked)

`cube_search.c` lists every cube of dimension 3 or 4 with distinct generators,
`a = A²` and `a + b_i = B_i²`, for `1 ≤ A ≤ L` and `0 ≤ B_i ≤ L` (comment in the file). The base is
a point of the cube, so it is always a square. `B_i < A` gives negative generators, which are
included. `A = 0` is left out: it would need a perfect cuboid, and none is known. Results:

| L    | dimension 3 | dimension 4 |
|------|-------------|-------------|
| 300  | 89          | 0           |
| 500  | 260         | 0           |
| 2000 | 2539        | 0           |

FC requires only `b_i ≠ 0`, so a generator may repeat. It can repeat at most twice: three equal
generators `b` give the four-term progression `a, a + b, a + 2b, a + 3b` of squares, and
`variants.no_four_term_ap` forbids that. A twice-repeated generator `b` makes the cube a union of
three-term progressions of squares with common difference `b`. These correspond to
Pythagorean triangles (legs `u < v`) through `x = v − u`, `b = 2uv`. `repeated_gen.py H` groups
the triangles with hypotenuse `≤ H` by `uv` and looks for four progressions whose starts `s`
satisfy `s₁ + s₄ = s₂ + s₃`, which is a dimension-4 cube `a + {0,b} + {0,b} + {0,c} + {0,e}`.
With `H = 10⁶` it finds 17039 classes with at least three progressions (at most 5 per class)
and no such cube.

So no dimension-4 cube in the squares is known here, and FC's statement for `d ≥ 4` stays open.
