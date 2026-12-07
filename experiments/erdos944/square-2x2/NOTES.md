# Four square tiles for Erdős #944

Run `python3 -B check.py` in this directory with Python 3.10 or later. The
checker uses only the standard library.

**Computation.** In `squareGraph s 2 2` on the residues modulo
`N = 4s² + 1`, the minimum number of edges spanned by `s² + 1` sites is
exactly `s` in each row below. The checker builds adjacency from the short
displacements `i + 2s·j (mod N)`, where `|i|, |j| < s`. All other
displacements give edges. Translation preserves adjacency and takes any
chosen vertex to 0, so it suffices to search subsets containing 0.
[Square graph definition](../../../ErdosSwarm/Erdos944Square.lean)

| Side s | N | Subset size | Subsets containing 0 | DFS nodes | Minimum edges |
|---:|---:|---:|---:|---:|---:|
| 2 | 17 | 5 | 1,820 | 82 | 2 |
| 3 | 37 | 10 | 94,143,280 | 29,109 | 3 |
| 4 | 65 | 17 | 488,526,937,079,580 | 33,144,835 | 4 |

**Computation of the minimum.** The depth-first search extends increasing
prefixes that span fewer than `s` edges and leave enough larger sites to finish.
The node count includes the root `{0}`. Once adding vertex `x` reaches the
edge threshold, all completions of that prefix reach it too. If `k` more
vertices are needed, the checker counts those completions as
`binom(N − 1 − x, k)`. Their sum accounts for every subset in the table.
For each side the program also checks and prints an attaining set
`T ∪ {s}`, where `T = {i + 2s·j | 0 ≤ i,j < s}`. For side 2 a second
enumeration counts the edges in all 1,820 subsets individually.

For an independent unpruned check at side 3, run the following in the same
directory. Two translates of `T` intersect exactly when their origins differ
by an element of `T − T`, the set of short displacements. The C program uses
tile disjointness for adjacency and counts the edges in each of the 94,143,280
subsets individually.

```sh
gcc -std=c11 -O3 exhaustive3.c -o /tmp/erdos944-exhaustive3
/tmp/erdos944-exhaustive3
```

**Computation of the coloring.** The checker translates `T` by
`1 + cs + 2ds²` for `c,d ∈ {0,1}`. It checks that each tile has `s²`
sites and spans zero edges, and that the four tiles partition the nonzero
residues. Translating this partition gives a four-coloring after deleting
any vertex.

**Computational conclusion.** Deleting at most `s − 1` edges leaves an edge
in every `(s² + 1)`-subset. Each independent set therefore has size at most
`s²`. Together with the vertex count and coloring, this gives the three
conditions of `Hyp944 (squareGraph s 2 2) (s²) 4 (s−1)`. The criterion gives
`IsErdos944 5 r` for `r = 1, 2, 3` on the respective graphs. These instances
are supported here by the finite computation. The repository already has a
Lean proof for `r = 1`.
[Finite graph criterion](../../../ErdosSwarm/Erdos944LargeK.lean) ·
[Dirac case for k ≥ 5](../../../ErdosSwarm/Erdos944KGeFive.lean)
