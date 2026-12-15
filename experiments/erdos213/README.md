# Erdős #213: an integral heptagon in general position (FC `variants.KK08`)

`ErdosSwarm/Erdos213.lean` proves `Erdos213For 7` with an explicit witness. This directory
holds the search that found it, plus an independent exact check. [Lean-checked]: the theorem.
[computation]: the search, which only produces the witness that Lean then checks.

Search (base = a diameter pair on the x-axis, `d = 22270`). Every integer triangle `(d, r, s)` with
`r, s ≤ d` gives a point `(x, y)` with `x = (d² + r² − s²)/(2d)` and `y = m·√D/(2d)`, where
`(d+r+s)(−d+r+s)(d−r+s)(d+r−s) = D·m²` and `D` is squarefree. Points of the same characteristic
`D` are grouped, and a DFS looks for 5 of them that, together with the two base points, have
pairwise integer distances, no three collinear and no four concyclic (exact integer tests).

    gcc -O2 -o chars chars.c && ./chars 22270 100000 > ch22270.txt   # ~1.5 min, 518,597 rows
    python3 -I -u allchar.py ch22270.txt 22270 7                      # a few minutes
    python3 -I verify.py                                              # exact Fraction check

`allchar.py` prints one witness, with characteristic `D = 2002 = 2·7·11·13`. `verify.py` rechecks it
in `Fraction`s: 21 integer distances (diameter 22270), 35 non-collinear triples and 35
non-concyclic quadruples (circumcentre of three points, compared with the fourth).
The diameter 22270 was tried because we recalled it as Kreisel–Kurz's; the paper was not available
offline, so we did not compare our point set with theirs. The Lean proof does not depend on this.
