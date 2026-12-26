# MOBTERM_LK21 — odd cycle transversals of size 21 and τ_nhp ≥ 7 for the 138-edge covers H′ = G[X] ∪ S′ (Erdős #530, BOUND P9bf, t-7d51885bb5)

Erdős #530, BOUND P9bf. This note answers both items of [MOBTERM_LK17 §5](MOBTERM_LK17.md) [open]. Notation is that of MOBTERM_LK7/LK10/LK17. $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($|X|=2473$), $G[X]$ is the four-relation graph (2,583 edges), and $S'$ is [mobterm_lk10_S138.txt](mobterm_lk10_S138.txt) or [mobterm_lk10_S138P.txt](mobterm_lk10_S138P.txt). Both files are SHA-256 checked by `mobterm_lk17.host`. $H'=G[X]\cup S'$ has 2,721 edges. [Script](mobterm_lk21.py) · [Log](mobterm_lk21.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**

| cover | $\nu_{\rm nhp}(H')$ | $\tau_{\rm nhp}(H')$ | before (LK17) |
|---|---|---|---|
| S138 | $2\le\nu\le 21$ | $7\le\tau\le 21$ | $2\le\nu\le44$, $2\le\tau\le88$ |
| S138P | $2\le\nu\le 21$ | $7\le\tau\le 21$ | $2\le\nu\le44$, $2\le\tau\le88$ |

The lower bound $\nu\ge2$ is LK17 §1's. The upper bounds come from §1 here (**[paper proof]** MOBTERM_LK11 §2 lemma, plus an **[exact computation]** check of $T$). The bound $\tau\ge7$ comes from §2 here (**[exact computation + paper proof]**). The exact values of $\nu$ and $\tau$ are **[open]**.

## 1. Upper bound: an odd cycle transversal of H′ [paper proof + exact computation]

**Lemma (MOBTERM_LK11 §2).** If $H'-T$ is bipartite, then $\nu_{\rm nhp}(H')\le\tau_{\rm nhp}(H')\le|T|$. Bipartite graphs are perfect, hence h-perfect, so $T$ is admissible for $\tau$. Also $\nu\le\tau$ always holds. ∎

The script hard-codes one set $T$ per cover and checks the following without a solver, using `mobterm_lk11.two_colour` (a BFS 2-colouring over the adjacency `nb` of $H'$, which includes the $S'$ edges):

- $H'$ itself is not bipartite.
- $H'-T$ is 2-colourable.
- $T$ is inclusion-minimal: for each $v\in T$, $H'-(T\setminus\{v\})$ is not bipartite.

The results:

- **S138:** $|T|=21$, below LK6's host's 22. $T$ touches 14 of the 161 $S'$ vertices.
- **S138P:** $|T|=21$, also below 22. $T$ touches 15 $S'$ vertices.

The S138P set is also an OCT of the S138 host, but the S138 set is not an OCT of the S138P host (both checked). Both sets are listed in the log.

**How the sets were found.** The search code is not part of this check. It is `search_oct.py`, kept in the author's workspace, and only the hard-coded sets are certified. Like LK11's search, it first deletes vertices of degree ≤ 1 repeatedly. It then contracts every maximal degree-2 path into one parity edge, leaving 263 branch vertices and 511 paths. HiGHS then solves the OCT MILP: delete variables for the branch vertices, a cut variable for each path with an inner vertex, and a colour variable for each branch vertex. A cut path contributes its first inner vertex.

With a 240 s limit, HiGHS returned 21 (S138) and 22 (S138P), with dual bounds 13 and 15 at the limit. With a 600 s limit it returned 21 for both, with dual bounds 14 and 16; the hard-coded sets are from that run. These bounds are solver-reported, not certified. **Optimality is not claimed.** The minimum OCT size lies somewhere in 14..21 (resp. 16..21), solver-reported. LK14's certified fractional odd cycle packing method, which gave $\ge20$ for LK6's host, was not re-run here. **[open]**

## 2. Lower bound: the LK12 family re-run on H′ [exact computation + paper proof]

This is MOBTERM_LK12's construction verbatim, with $H'$ in place of $H$:

- **Lemma F witnesses.** `mobterm_lk9.lemma_f_witnesses(paths, S′, nb)` routes all 330 MOBTERM_TAU6 Lemma F specs in $G[X]$. It keeps a spec only if no $S'$ edge has both ends inside, so that $H'[U]=G[X][U]$, and only if $H'[U]$ is exactly a $K_4$ subdivision certified by `ep3.certify` ($w\cdot x>\alpha_w$). For both covers, 204 specs contain an $S'$ edge, 0 fail certification, and **125** distinct witnesses remain.
- **S′-atoms.** Balls of radius 2, 3 and 4 in $H'$, at most 36 vertices, are taken around each of the 161 $S'$ vertices and each of the 138 $S'$ edges (299 centres). Each certifying ball is shrunk both ascending (`mobterm_lk7.shrink`) and descending (`mobterm_lk12.shrink_desc`). Every resulting atom is re-certified by `mobterm_lk7.certify_exact`: `census.check_point` with $w=1$ and a rational $x$, on the induced subgraph $H'[U]$, since it uses `nb[v] & U`. Each atom is asserted to contain an $S'$ edge. This gives **17** atoms for S138 (sizes 10–17) and **21** for S138P (sizes 8–19).
- **Hitting number.** Any $T$ with $H'-T$ h-perfect meets every member of the family, because h-perfection passes to induced subgraphs [paper proof]. HiGHS gives a minimum hitting set of **7** for both families (142 resp. 146 witnesses, mip_gap 0), and the returned set is asserted to hit every witness. The bound is then rechecked without the solver, as in LK12 §2 (`mobterm_lk12.can_hit` over the inclusion-maximal incidence classes; a dominated vertex can be swapped for a dominating one [paper proof]). The check confirms that no 6-set hits the family and that a 7-set does. The classes number 117 (59 maximal) for S138 and 122 (62 maximal) for S138P.

So $\tau_{\rm nhp}(H')\ge7$ for both covers. This is one more than LK6's host ($\tau\ge6$, LK12). The S′-atoms alone need only 2 vertices. The 125 Lemma F witnesses fit in $H'$, one more than the 124 that fit in LK6's host, because $S'$ has fewer edges.

## 3. What this means for c, compared with LK6's host [paper proof]

LK6's host has $2\le\nu\le\tau\le22$ and $\tau\ge6$ (MOBTERM_LK11/LK12). The 138-edge covers now have essentially the same window: $2\le\nu\le21$ and $7\le\tau\le21$. The upper bounds of LK17 (44/88) are no longer the obstacle. The ratio argument $c\ge\tau/\nu$ needs an *upper* bound on $\nu$ together with a lower bound on $\tau$. Here the best proved ratio is still only $\tau/\nu\ge7/21$ for both covers, so neither cover gives a useful bound on $c$, just as LK6's host does not ($6/22$). Only a structural bound $\nu\le$ a single-digit number would change this. Every transversal-type bound here is $\ge$ the true OCT size, which is at least 14–16 (solver-reported). The $c\ge10$ from the $L=13$ host (MOBTERM_TAU6 §4) is unaffected.

## 4. Open [open]

- The exact OCT sizes, or a certified OCT lower bound as in [MOBTERM_LK14](MOBTERM_LK14.md).
- *Update ([MOBTERM_LK28](MOBTERM_LK28.md), items 1–2):* certified min OCT ≥ 17 and min $T'$ ≥ 17 for both covers. A MILP (not certified) gives min $T'$ ≥ 20, so LK9's lemma cannot beat 21.
- *Update ([MOBTERM_LK26](MOBTERM_LK26.md), P9bl):* certified min OCT ≥ 18 and min $T'$ ≥ 17 for both covers (fractional odd-cycle packings); the fractional OCT is ≈17.60 / ≈17.99, so packings stop at 18.
- *Update ([MOBTERM_LK39](MOBTERM_LK39.md), P9cc):* $\tau_{\rm nhp}(H')\le18$ for both covers, improving the 21 from the OCTs above, by splitting at a vertex and an edge into pieces with at most one apex. With §2, $7\le\tau_{\rm nhp}(H')\le18$; optimality is open.
- *Update ([MOBTERM_LK46](MOBTERM_LK46.md), P9ck):* $\tau_{\rm nhp}(H')\ge12$ for both covers, improving the 7 of §2 with odd-$K_4$ witnesses that run through $S'$ edges. So $12\le\tau_{\rm nhp}(H')\le18$.
- A structural upper bound on $\nu_{\rm nhp}(H')$ that does not go through a transversal. The local atoms of LK17 §2 pairwise intersect, so $\nu=2$ remains plausible.
- A larger certified family for $\tau$: balls above 36 vertices were too costly in LK12 §3.

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`, `mobterm_lk7`, `mobterm_lk9`, `mobterm_lk11`, `mobterm_lk12`, `mobterm_lk17`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk21.py | cmp - mobterm_lk21.log
```

The run takes 2:59 wall-clock at 122 MB peak RSS (`/usr/bin/time -v`, host load about 2–4 on 4 CPUs). Timing goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
