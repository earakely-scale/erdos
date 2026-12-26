# MOBTERM_LK29: τ_nhp(H) ≤ 21 for the L = 11 host

Erdős #530, BOUND P9bo (t-fc817e8dd0). This note answers [MOBTERM_LK25 §4](MOBTERM_LK25.md) item 2 (route (b)). $H=G[X]\cup S$ is built by `mobterm_lk7.build()`: 2,473 sites, 2,583 edges of $G[X]$ and 187 $S$ edges, with $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`. [Script](mobterm_lk29.py) · [Log](mobterm_lk29.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a).**
$$7\ \le\ \tau_{\rm nhp}(H)\ \le\ 21\qquad(\text{LK11: }\le 22).$$
**[exact computation + paper proof]** The upper bound is this note's. The lower bound 7 is [MOBTERM_LK25](MOBTERM_LK25.md)'s and is not touched here.

## 1. Certificate [paper proof]

$T=T_H\setminus\{19390\}$, where $T_H$ is [MOBTERM_LK11](MOBTERM_LK11.md)'s 22-vertex odd cycle transversal. $H-T$ is not bipartite, but $(H-T)-19390=H-T_H$ is. So every block of $H-T$ is bipartite or almost bipartite with apex 19390, or is an edge (a clique). The h-perfection rules are those of [MOBTERM_LK24 §1](MOBTERM_LK24.md):
- bipartite graphs and cliques are perfect;
- almost bipartite graphs are t-perfect (Fonlupt–Uhry 1982), and so are series-parallel graphs (Boulala–Uhry 1979);
- t-perfect graphs are h-perfect;
- h-perfection is preserved under clique-sums (Chvátal 1975), and the blocks of a graph are glued along cut vertices, which are 1-cliques.

So $H-T$ is h-perfect and $\tau_{\rm nhp}(H)\le 21$. ∎

## 2. The check [exact computation]

`mobterm_lk29.py` rebuilds $H$ with `mobterm_lk7.build()` (unchanged) and hard-codes $T$. It asserts that $T = T_H(\text{LK11})\setminus\{19390\}$. It then certifies every block of $H-T$ (`mobterm_lk9.blocks`) with LK24's own routine, `mobterm_lk24.certify`/`split`, imported unchanged; that routine returns a class only on a positive witness. There is no solver in the check path. Finally it re-checks the apex explicitly: $H-T$ is not 2-colourable, and $H-T-19390$ is.

Result (log): 169 blocks and no clique cutsets needed. The pieces are 165 cliques (single edges), 3 bipartite blocks and 1 almost bipartite block on 2,278 vertices.

## 3. Why not lower; what is left [open]
**Update (P9bt).** [LK33](MOBTERM_LK33.md) moves four sites of LK11’s cut and separates three restored apices at one edge, giving τ_nhp(H) ≤ 19.

The one-apex route cannot go below OCT(H) − 1. LK14 certifies OCT(H) ≥ 20, so this route gives at best |T| ≥ 19, and only if an OCT of size 20 exists (none is known; the best known is 22). Search drafts, not part of the check:
- **Greedy put-back.** Starting from $T$ and putting back a second vertex of $T_H$ (all 21, in 3 random orders) never left every block bipartite or almost bipartite with a put-back vertex as apex. The large block stays 2-connected, so both odd-cycle sources sit in one block. Going lower needs clique cutsets or series-parallel pieces separating the apexes, or a stronger certificate for large pieces (e.g. no odd-$K_4$ subdivision, Gerards–Shepherd). **[open]**
- **A smaller OCT.** An OCT MILP (scipy/HiGHS) on $H$ with a 480 s limit found only 25, with dual bound 13. A size-21 or size-20 OCT would give τ ≤ 20 or 19 by the same argument. **[open]**

No Lean changes. Imported modules (`mobterm_lk7`, `mobterm_lk9`, `mobterm_lk11`, `mobterm_lk24` and their imports) are unchanged. The only other change is a one-line link in LK25 §4.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk29.py | cmp - mobterm_lk29.log
```

The run takes 43 s (measured) at 94 MB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
