# MOBTERM_LK28 — what blocks a transversal bound ν_nhp(H′) < 21 for the 138-edge covers

Erdős #530, BOUND P9bn. This note answers [MOBTERM_LK21 §4](MOBTERM_LK21.md) items 1–2 by route (c), a sharp reduction. Notation is that of MOBTERM_LK7/LK10/LK17/LK21: $H'=G[X]\cup S'$, with $S'$ = [mobterm_lk10_S138.txt](mobterm_lk10_S138.txt) or [mobterm_lk10_S138P.txt](mobterm_lk10_S138P.txt) (SHA-256 checked by `mobterm_lk17.host`). [Script](mobterm_lk28.py) · [Log](mobterm_lk28.log) · [Data](mobterm_lk28_packings.json)

## 1. Result

For **both** covers:

- **[paper proof + exact computation]** Every set $T'$ as in MOBTERM_LK9 §1 has $|T'|\ge17$, and every odd cycle transversal has $|T|\ge17$. So LK9's lemma ($\nu\le1+|T'|$) can give at best $\nu_{\rm nhp}(H')\le18$, and LK11's ($\nu\le\tau\le|T|$) at best $\nu\le17$. LK21 had only the solver-reported bounds 14 (S138) and 16 (S138P).
- **[solver computation, not in the check path]** A lazy hitting-set MILP (scipy `milp`, details in §3) gives $\min|T'|\ge20$ for both covers. If this is right, LK9's lemma cannot beat LK21's $\nu\le21$ for either cover: $1+|T'|\ge21$. An OCT then also has $|T|\ge20$, so the OCT route could gain at most one (to $\nu\le20$), and only if an OCT of size 20 exists.
- **[open]** A structural bound $\nu_{\rm nhp}(H')<21$ needs an argument that is not a transversal argument. Routes (a) and (b) were not achieved (§4).

**The obstruction, stated precisely.** Both transversal routes are bounded below by the fractional packing number of the odd cycles of $H'$ that use an $S'$ edge. This number is ≥ 16.6155 (S138) and ≥ 16.9721 (S138P), certified exactly. To get past 21 by a transversal, $|T'|\le19$ is needed, inside a window where an exact certificate shows ≥ 17 and the solver shows ≥ 20.

## 2. Proof of the lower bound [paper proof + exact computation]

**Lemma.** Let $C$ be an odd cycle of $H'$ that uses an $S'$ edge. Every OCT $T$ of $H'$ meets $C$. Every $T'$ such that each block of $H'-T'$ containing an $S'$ edge is bipartite also meets $C$.

*Proof.* The first claim is the definition of an OCT. For the second: if $C$ avoids $T'$, then $C$ is a 2-connected subgraph of $H'-T'$, so it lies in one block. That block contains an $S'$ edge and the odd cycle $C$, so it is not bipartite, a contradiction. ∎

So if weights $y_C\ge0$ on such cycles have every vertex load $\sum_{C\ni v}y_C\le1$, then $|T|,|T'|\ge\sum_C y_C$ (weak LP duality).

The script loads the packings from the data file (SHA-256 checked) and rechecks with `Fraction`s, without a solver:

- each column is a list $P$ of distinct vertices of odd length $\ge3$;
- consecutive vertices are adjacent in $H'$ (the `nb` of `mobterm_lk17.host`, which includes $S'$);
- the closing edge $P_{-1}P_0$ is an $S'$ edge;
- the weights are positive multiples of $10^{-4}$.

The certified value is $\sum y$ divided by the maximum vertex load:

| cover | columns | lengths | triangles | $\sum y$ | max load | value | $\min|T'|,\min|T|\ge$ |
|---|---|---|---|---|---|---|---|
| S138 | 124 | 3..313 | 10 | 33231/2000 | 1 | 16.6155 | 17 |
| S138P | 126 | 3..477 | 13 | 21213/1250 | 9999/10000 | 16.9721 | 17 |

As a consistency check, LK21's two 21-vertex OCTs each meet every column.

**How the packings were found.** The search code is not part of the check. It ran column generation: the LP over odd cycles through an $S'$ edge, with pricing by parity Dijkstra under the LP duals and only simple closed walks kept. The weights were then rounded down to $10^{-4}$. The LP optima found were 16.6217 (S138) and 16.98–17.01 (S138P).

## 3. The MILP bound 20 [solver computation, not in the check path]

The minimum $T'$ is the minimum hitting set of all odd cycles through an $S'$ edge. The ILP was solved lazily. It was seeded with the packing columns. Separation ran `mobterm_lk9.bad_blocks` on $H'-T'$ for the ILP's current $T'$ and added simple odd cycles through an $S'$ edge inside a bad block. The fallback constraint was the bad block's vertex set, which is also valid by the lemma. With HiGHS through scipy `milp`:

- **S138P:** status optimal with objective 20 on 952 constraints (iteration 11), and again at 1,024 and 1,595 constraints.
- **S138:** status optimal with objective 20 on 1,392 constraints under a 300 s per-solve limit, and at every later iteration up to 2,073 constraints. A 60 s limit only reached 18–19.

Every ILP optimum found was still an invalid $T'$ (one bad block left). So these runs give only the lower bound 20. No $T'$ of size 20 was found.

The gap between the LP value (≈17) and the ILP value (20) is 3. A naive vertex branch-and-bound certificate with rational leaf packings did not finish (4,000 nodes in 11 min, depth up to 53). So the bound 20 is **not** certified here.

## 4. Routes (a) and (b), not achieved [exact computation, offline, not in the check path]

- **Route (b), ν ≥ 3.** Take LK21's certified family: 125 Lemma F witnesses plus the 17 (S138) or 21 (S138P) $S'$-atoms. Its maximum disjoint packing is 2 for both covers. The atoms pairwise intersect. Every atom lies inside the 161 $S'$ vertices, and the third witness $W_F$ avoids them. The small components of $H'[S'\text{-vertices}]$ (≤ 37 vertices) give no $w=1$ certificate.
- **Route (a), a smaller T′.** LK21's OCTs are already inclusion-minimal as $T'$. No 2→1 swap works within radius 7 (25,905 checks). By §1–3 any $T'$ has $\ge17$ vertices (certified) and $\ge20$ (solver).

## 5. Open [open]

- Certify $\min|T'|\ge20$ (or $\min$ OCT $\ge20$) without a solver, e.g. with Chvátal–Gomory cuts on the odd-cycle family, each checked by brute force on its support.
- Decide whether an OCT of size 20 exists. That would give $\nu\le20$.
- [LK34](MOBTERM_LK34.md) settles both questions above. For both covers the minimum LK9 set and the minimum OCT each have size 21.
- Find a non-transversal argument that two disjoint non-h-perfect induced subgraphs of $H'$ force the third to meet them. This is what $\nu=2$ would need.

No Lean changes. Imported modules (`mobterm_lk17`, `mobterm_lk21` and what they import) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by the imported modules; the check itself uses no solver):

```sh
python3 -IB mobterm_lk28.py | cmp - mobterm_lk28.log
```

The run takes 0:47 wall-clock at 96 MB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
