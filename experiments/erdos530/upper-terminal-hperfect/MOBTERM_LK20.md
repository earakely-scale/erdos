# MOBTERM_LK20: ν_nhp, τ_nhp and τ*_nhp of the L = 10 final graph on U∩X

Erdős #530, BOUND P9be (t-99952c10d6). This note answers [MOBTERM_LK16 §4](MOBTERM_LK16.md) item 1 [open]. $F$ is the final graph on $U\cap X$ of the $L=10$ padded-host run: 2,403 sites, 3,077 edges, Δ = 9. Here $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`. Notation is that of MOBTERM_LK11/LK16 and FRACCOVER. [Script](mobterm_lk20.py) · [Log](mobterm_lk20.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**
$$\nu_{\rm nhp}(F)\ge 6,\qquad \tfrac{221}{30}\le\tau^*_{\rm nhp}(F)\le\tau_{\rm nhp}(F)\le 90,\qquad 8\le\tau_{\rm nhp}(F).$$
**[exact computation + paper proof]**

For comparison, MOBTERM_LK11/LK12 give $2\le\nu\le22$ and $6\le\tau\le22$ for the $L=11$ host $H$. The lower bounds for $F$ are larger. The upper bound is much weaker: $F$ has 613 `4no` edges where $H$ has 187 $S$ edges, and they create many short odd cycles. No upper bound on $\nu_{\rm nhp}(F)$ below $\tau\le90$ is proved.

**One line on MOBTERM_LK2.** $F$'s structure does not help LK2's core argument. Every certified witness in $F$ is a local atom made by `4no` edges, and 70 sites of $X$ are removed, while LK2 needs all of $X$ in $U$ and the global Möbius odd-$K_4$ witnesses (LK16 §3, all of which die).

## 1. Rebuilding F [exact computation]

The script calls `mobterm_lk16.replay_full` (imported unchanged) on `mobterm_lk8.core()`. It asserts $|U\cap X|=2403$ and $|E(F)|=3077$, which are LK16's counts.

## 2. Lower bounds from certified atoms

**Atoms [exact computation].** The script hard-codes 42 atoms found by LK16 Part W2's search, rerun on the rebuilt $F$ with the same parameters and helpers. That rerun found 42, the same count LK16 reports, and they include the ten smallest that LK16's log lists. The atoms are balls of radius 2 or 3, of at most 40 vertices, around the 584 ends of the surviving `4no` edges, shrunk to minimal sets. The search code is not part of this check. For each atom $A\subseteq U$, `mobterm_lk7.certify_exact(A, F)` gives a rational $x$ that `census.check_point` checks against every clique and odd-cycle inequality of $F[A]$, with $\mathbf 1\cdot x>\alpha(F[A])$. So $F[A]$ is not h-perfect. Sizes run from 6 to 23 vertices; the log has the (size, $w\cdot x$, $\alpha$) histogram.

**ν [paper proof].** Six of the atoms are pairwise vertex-disjoint (checked), with sizes 8, 12, 13, 13, 14 and 14. So $\nu_{\rm nhp}(F)\ge6$. Six is the most any disjoint subfamily of the 42 achieves (solver, not certified; only the six are used).

**τ\* and τ [paper proof].** $Y$ gives rational weights on 18 atoms, with denominators dividing 60. Every vertex has total weight at most 1 (checked in `Fraction`s), and $\sum Y=221/30\approx7.367$. A set $T$ with $F-T$ h-perfect has to meet every non-h-perfect induced subgraph, because h-perfection passes to induced subgraphs. So any $y$ feasible for $\tau^*_{\rm nhp}$ has $y(A)\ge1$ for every atom. Then
$$\sum_v y_v\ \ge\ \sum_v y_v\sum_{A\ni v}Y_A\ =\ \sum_A Y_A\,y(A)\ \ge\ \sum_AY_A .$$
This gives $\tau^*_{\rm nhp}(F)\ge221/30$, and $\tau_{\rm nhp}(F)\ge\tau^*_{\rm nhp}(F)$ gives $\tau_{\rm nhp}(F)\ge8$. HiGHS reports $221/30$ as the optimum of the fractional packing LP over these 42 atoms, and 9 as their integral hitting number. Neither is certified; only the 221/30 packing is checked.

## 3. Upper bound: a transversal with every block of F − T simple [paper proof + exact computation]

**Lemma.** Let $T\subseteq V(F)$ be such that every block of $F-T$ is an edge, a bipartite graph or an odd cycle. Then $F-T$ is h-perfect, and so $\tau^*_{\rm nhp}(F)\le\tau_{\rm nhp}(F)\le|T|$.

*Proof.* Edges and bipartite graphs are perfect. Odd cycles are t-perfect. All of these are h-perfect. A cut vertex is a clique cutset, and so is the empty set between components. By Chvátal's clique-cutset theorem (1975), STAB of a graph glued along a clique is the intersection of the pieces' STABs. Each piece's polytope is cut out by its clique and odd-cycle inequalities, and these are also clique and odd-cycle inequalities of the whole graph. Induction over the block tree finishes the proof. ∎

**The sets [exact computation].**
- $T_{\rm BIP}$ has 96 vertices, and $F-T_{\rm BIP}$ is bipartite (checked by BFS 2-colouring).
- $T\subset T_{\rm BIP}$ has 90 vertices. It is checked with `mobterm_lk9.blocks`, unchanged: the blocks of $F-T$ are 711 edges, 10 bipartite blocks and 6 chordless odd cycles.

**How the sets were found.** This search code is not part of the check. $T_{\rm BIP}$ comes from an odd cycle transversal MILP (vertex and colour variables) on the 2-core of $F$, 2,366 vertices and 3,041 edges, run in HiGHS with a 420 s limit. $T$ was then found greedily, putting back vertices of $T_{\rm BIP}$ in order of degree while the block condition held. HiGHS reported a dual bound of 78 for the OCT (not certified). So the bipartite route cannot give much below about 78.

## 4. What remains [open]

- **The gap $8\le\tau\le90$, and $\nu\ge6$ with no upper bound below 90.** Two things block closing it.
  - The certified atoms come only from balls around `4no` ends. A search with radius up to 4 and at most 60 vertices did not finish in 20 min, because `census.holes` grows quickly.
  - Every upper bound here comes from a transversal to simple blocks. $F$'s 613 `4no` edges make the 2-core one large non-bipartite structure, and the OCT is at least about 78 (solver-reported).
  - Shrinking the upper bound needs an h-perfection certificate for larger blocks (for example via clique cutsets of size 2, or exact STAB checks of small blocks). **[open]**
  - [MOBTERM_LK24](MOBTERM_LK24.md) (P9bi) lowers the upper bound to $\tau_{\rm nhp}(F)\le72$. It uses clique cutsets (edges, triangles) and series-parallel and almost-bipartite pieces, and lists the remaining small pieces.
- **The integral hitting number 9 of the 42-atom family** (solver) would give $\tau\ge9$ once certified, for example by a branch-and-bound proof checked in exact arithmetic. **Answered in [MOBTERM_LK23](MOBTERM_LK23.md):** an exact branch-and-bound with no solver proves the hitting number is exactly 9, so $9\le\tau_{\rm nhp}(F)\le90$ (with LK24: $\le72$).
- Out of scope, as the task says: P9bc/P9bd (Δ, realisability), the $L=11$ host's ν/τ (P9aw–P9bb), and the value of $c$ (LK16 §4 item 2).

No Lean changes. Imported modules (`mobterm_lk16`, `mobterm_lk8`, `mobterm_lk7`, `mobterm_lk9` and their helpers) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk20.py | cmp - mobterm_lk20.log
```

The run takes about 66 s (66 s measured) at 1.3 GB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
