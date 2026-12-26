# MOBTERM_LK39 — τ_nhp(H′) ≤ 18 for both 138-edge covers

**Outcome (a) [paper proof + exact computation].** Erdős #530, BOUND P9cc
(t-3434a838cc). For each cover $H'=G[X]\cup S'$ of [LK21](MOBTERM_LK21.md)
(S138 and S138P), deleting 18 sites leaves an h-perfect graph. This improves
the upper bound 21 of LK21 §1, which came from an odd cycle transversal (OCT).
With LK21 §2, $7\le\tau_{\rm nhp}(H')\le18$ for both covers. Whether 18 is
optimal is **[open]**.
[Checker](mobterm_lk39.py) · [Log](mobterm_lk39.log)

## 1. The certificates [exact computation]

Both graphs have 2,473 sites and 2,721 edges and are rebuilt with
`mobterm_lk17.host`, which checks the SHA-256 of each $S'$ file.

- **S138**, $T$ = 12705 14424 16134 17853 18426 18617 19190 19372 19572 19772
  19954 20527 20718 21291 23010 24729 26448 28176.
- **S138P**, $T$ = 10968 12687 14415 16134 17853 18426 18617 19190 19572 19754
  19772 19954 20527 20718 21291 23010 24720 26430.

In both cases $T$ together with three further sites, the *apices*, is a
21-site OCT. The apices are not deleted. They end up in different pieces after
two splits, first at one vertex and then at the edge {19381, 19763}:

| cover | first cut | pieces with an apex (sites, edges, apex) | bipartite pieces (sites, edges) |
|---|---|---|---|
| S138 | vertex 14415 | (2393, 2551, 10986), (23, 32, 17662), (22, 31, 21482) | 2 × (9, 7), (5, 4) |
| S138P | vertex 24729 | (2401, 2558, 28158), (23, 33, 21482), (22, 31, 17662) | (9, 7), (5, 4) |

Each piece is a component together with the cutset, so cut sites are counted
in every piece containing them. The first cut leaves a 43-site piece, and the
edge splits that piece into the 23-site and 22-site ones. The checker verifies:

- each cutset is a vertex or an edge of $H'-T$, and removing it disconnects
  the piece being split;
- every edge of the split piece lies in one of the new pieces;
- the final pieces cover all 2,455 surviving sites and all surviving edges
  (2,631 for S138, 2,632 for S138P);
- every piece has at most one apex, and is properly 2-coloured, edge by edge,
  once that apex is removed;
- each piece with an apex is not bipartite as it stands.

The sets, apices and cutsets are hard-coded. The checker calls no solver and
does no search.

## 2. Why this gives h-perfection [paper proof]

[LK33 §2](MOBTERM_LK33.md) proves that a graph that is bipartite after deleting
at most one vertex is h-perfect, and that gluing h-perfect pieces along a common
edge $K$ keeps h-perfection. See also [LK24 §1](MOBTERM_LK24.md) for the
clique-sum statement. For a single vertex $K=\{v\}$ the gluing is the same and
simpler. If $x$ satisfies the nonnegativity, clique and odd-cycle inequalities
of the whole graph, its restriction does so on every piece. Each piece therefore
has a random stable set with marginals $x$, and in each one $v$ is selected with
probability $x_v$. Decide $v$ once, then sample the pieces independently given
that choice. The union is stable, because every edge lies in a piece, and it
has marginals $x$.

Apply this from the last split back to the first. The 43-site piece is h-perfect
by gluing along {19381, 19763}, and then $H'-T$ is by gluing along the first cut
vertex. So $\tau_{\rm nhp}(H')\le|T|=18$. ∎

## 3. Search and scope

The sets were found by a randomized local search, which is not in the repository
and is not part of the check. It walks over OCTs of $H'$, reduced to the 263
branch vertices, and restores sites whenever the pieces still have at most one
apex each. The task creator's probe had found 18 (S138) and 19 (S138P). Short
runs from several seeds did not reach 17 for either cover. That is no evidence
of optimality beyond those runs, and no claim is made. **[open]**

The method only sees decompositions by vertex and edge cutsets into pieces with
one apex. A smaller $T$ could also leave an h-perfect graph of another kind.
The bounds on $\nu_{\rm nhp}(H')$ improve with it: $\nu\le\tau\le18$, so
$2\le\nu_{\rm nhp}(H')\le18$. No bound on $c$ changes, and neither do the
asymptotic Sidon bounds.

*Update ([MOBTERM_LK45](MOBTERM_LK45.md), P9cj):* both sets are inclusion-minimal: putting back any one of the 18 sites, on either cover, gives a graph that is not h-perfect. Whether $\tau_{\rm nhp}(H')\le17$ stays open.

## 4. Reproduction [exact computation]

From this directory, with NumPy and SciPy installed for the unchanged imports:

```sh
python3 -IB mobterm_lk39.py | cmp - mobterm_lk39.log
```

The measured run took 68.4 s with peak RSS 94,616 KiB, on a 4-CPU host with load
about 13. Both figures go to stderr. No Lean files change.
