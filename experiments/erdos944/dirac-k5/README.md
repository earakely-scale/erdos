# Erdős #944, Dirac's conjecture at k = 5: the witness C₁₇(1, 3, 4, 5)

Lean: `ErdosSwarm/Erdos944.lean` (`dirac_conjecture_k_eq_5`), exported in `ErdosSwarm/Results.lean`.
Root-import check: `lake env lean experiments/erdos944/dirac-k5/CheckDirac5.lean`.

## Rerunning the search (computation, not part of the Lean proof)

```
gcc -O2 -o circ experiments/erdos944/dirac-k5/circ.c
./circ 5 17        # circulants C_n(S), 5 ≤ n ≤ 17: 5-chromatic, vertex-critical, no critical edge
python3 experiments/erdos944/dirac-k5/colors.py
```

`circ` finds nothing for n ≤ 16 and four connection sets for n = 17, printed first `S = 1,3,4,5`.
The other three (`1,4,6,7`, `2,3,5,8`, `2,6,7,8`) are its images under multiplication by a unit of
ℤ/17, so they give isomorphic graphs. It runs in well under a second.

`colors.py` (standard library only) prints the 5-colouring used in the Lean file
(`x % 2 + 2 * (x / 4 % 2)`, vertex 16 coloured 4), shows that the graph has no 4-colouring, gives a
4-colouring of the graph minus vertex 16 (the Lean file rotates it for the other vertices) and
shows that deleting the edge {0, s} for s ∈ {1, 3, 4, 5} leaves a graph with no 4-colouring. Every
edge is a rotation of one of these four.
