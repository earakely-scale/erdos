# MOBTERM_LK33 — Three apices give τ_nhp(H) ≤ 19 at L = 11

**Outcome (a) [paper proof + exact computation].** Erdős #530, BOUND P9bt
(t-84011da94f). For the host $H=G[X]\cup S$ of [LK7](MOBTERM_LK7.md),
deleting 19 sites leaves an h-perfect graph. This improves the upper bound
21 in [LK29 §3](MOBTERM_LK29.md). Optimality remains **[open]**.
[Checker](mobterm_lk33.py) · [Log](mobterm_lk33.log)

## 1. Move the cut before restoring vertices [exact computation]

Start with the 22 sites $T_H$ of [LK11](MOBTERM_LK11.md). Move four sites
horizontally to column 5 (zero-based), so the new set contains all
grid sites of that column except the central site (row 5).

| Grid row | Old site | New site |
|---:|---:|---:|
| 1 | 12687 | 12696 |
| 2 | 14406 | 14415 |
| 9 | 26457 | 26448 |
| 10 | 28185 | 28167 |

Now put back **10977, 17662 and 20718**. Call the remaining deletion set $T$.
The key is that the three restored vertices lie in different components
after removing the two ends of the edge $K=\{18999,19381\}$ from $H-T$.
Each piece therefore needs at most one apex.

The checker rebuilds $H$ with `mobterm_lk7.build()` (2,473 sites, 2,583 base
edges and 187 extra edges). For each component $C$ of $(H-T)-K$ it takes
the induced piece on $C\cup K$. Each row counts both endpoints and the
common edge, including for the two components disjoint from the main
connected component of $H-T$.

| Pieces | Sites each | Edges each | Site removed for the two-colouring |
|---:|---:|---:|---:|
| 1 | 2390 | 2580 | 10977 |
| 1 | 29 | 45 | 17662 |
| 1 | 23 | 29 | 20718 |
| 2 | 10 | 8 | none |

The script verifies each colouring edge by edge and checks that the pieces
cover all 2,454 surviving sites and all 2,666 surviving edges. It also
checks the edge partition returned by `mobterm_lk9.blocks`. Of 123 blocks,
120 are single edges and one is a bipartite 4-cycle. The 2,291-site block
inherits the first apex. The 39-site block splits at $K$ and inherits the
other two apices. The last split works because no edge joins two different
components off $K$.

## 2. Why these checks suffice [paper proof]

We use the bipartite, almost bipartite and clique-sum cases of
[LK24 §1](MOBTERM_LK24.md). Here is a direct proof for this certificate.
Let $x$ satisfy nonnegativity, the clique inequalities and the odd-cycle
inequalities of $H-T$. We will realize $x$ as stable-set marginals.
The same inequalities hold on each piece by restriction. If only odd
holes are used in the definition, a chord splits an odd cycle into a
shorter odd cycle and an even cycle. The vertices outside the shorter
odd cycle pair off along the remaining path, so adding their edge
inequalities gives the original bound by induction.

**One piece.** Suppose deleting $a$ leaves sides $A,B$ of a bipartite
graph. Write $p=x_a$ and set $h_i=x_i$ on $A$, $h_j=1-x_j$ on $B$.
Every edge $ij$ from $A$ to $B$ has $h_i\le h_j$. In the bipartite case
alone a uniform threshold in $[0,1]$ selects $i$ when below $h_i$ and
$j$ when above $h_j$, giving the required distribution.

To include $a$, give each edge $ij$ length $h_j-h_i$ forward and zero
backward. Let $d$ be directed distance from $N(a)\cap A$, with infinity
allowed. At every $j\in N(a)\cap B$ we have $d_j\ge p$. Indeed a simple
path from the source set to $j$ of $2r+1$ edges has length
$r+1-\sum_{v\text{ on path}}x_v$ by summing over its forward edges.
Closing it through $a$ gives the odd-cycle inequality proving the bound.

Put $z_v=\min(h_v,p,d_v)$. Both $z$ and $h-z$ are nondecreasing from $A$
to $B$ along every edge, since $0\le z_j-z_i\le h_j-h_i$ by the two arc
lengths. Also $0\le z\le p$ and $0\le h-z\le1-p$. For the latter bound,
$h$ starts at most $1-p$ on the source set and increases along any path
by at most its length. Finally $z=0$ on $N(a)\cap A$ and $z=p$ on
$N(a)\cap B$ by the distance bound and the edge inequalities.

Sample one uniform point in the unit interval. In the first segment of
length $p$, select $a$ and apply the threshold rule with cutoffs $z$. In
the second, omit $a$, subtract $p$ from the point and use cutoffs $h-z$.
This excludes every neighbour when $a$ is selected. On $A$ the selection
probability is $z_i+(h_i-z_i)=x_i$, and on $B$ it is $1-h_j=x_j$.

**Gluing.** In every piece the intersection of the random stable set with
$K$ has the same law. It can be either endpoint alone with its prescribed
marginal or empty with the remaining probability. Sample this intersection
once, then sample each piece conditionally on that choice. The union is
stable because the pieces cover every edge, and has marginals $x$. This
proves h-perfection of $H-T$, hence $\tau_{\rm nhp}(H)\le19$.

## 3. Reproduction [exact computation]

From this directory with NumPy and SciPy installed for the unchanged
imports, run

```sh
python3 -IB mobterm_lk33.py | cmp - mobterm_lk33.log
```

No solver is called. The measured run took 41.89 s with peak RSS 95,484 KiB
(`/usr/bin/time -v`). Timing goes to stderr. No Lean files change.

**Update.** [MOBTERM_LK40](MOBTERM_LK40.md) shows that this split-and-apex rule gives no set of at most 18 sites with at most one site outside the shifted 22-site transversal of §1. Optimality of 19 stays [open].
[MOBTERM_LK44](MOBTERM_LK44.md) shows that eight of the 19 sites, among them 18617 and 19763, cannot be put back, alone or together.

**Scope.** This finite graph certificate leaves the asymptotic Sidon
bounds unchanged. For background see Phal–Gemini (Formal Conjectures
PR #8984) on the upper bound, and Bailleul–Riblet (arXiv:2605.03181),
the 3 October 2026 `xinjiegit/sidon-palomar` report
and Park (Zenodo 10.5281/zenodo.24528338) on lower bounds. The October
report is the earliest proof of the coefficient $2/(3\sqrt3)$ found in
the available references.
