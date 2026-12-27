# MOBTERM_LK24: τ_nhp(F) ≤ 72 for the L = 10 final graph

Erdős #530, BOUND P9bi (t-fc25bc161e). This note answers [MOBTERM_LK20 §4](MOBTERM_LK20.md) item 1 [open]. $F$ is LK20's final graph on $U\cap X$: 2,403 sites, 3,077 edges, $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`. [Script](mobterm_lk24.py) · [Log](mobterm_lk24.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a), with a (c)-type list of what is left.**
$$9\ \le\ \tau_{\rm nhp}(F)\ \le\ 72\qquad(\text{LK20: }\le 90).$$
**[exact computation + paper proof]** The upper bound is this note's. The lower bound 9 is [MOBTERM_LK23](MOBTERM_LK23.md)'s (P9bh; LK20 had 8) and is not touched here.

## 1. Certificate [paper proof]

**Lemma.** Suppose every block of $F-T$ splits, by repeated clique cutsets (an edge or a triangle $K$ whose removal disconnects the piece; pieces $P[C\cup K]$ for the components $C$), into pieces that are each a clique, bipartite, series-parallel ($K_4$-minor-free) or almost bipartite ($P-v$ bipartite for some $v$). Then $F-T$ is h-perfect, so $\tau_{\rm nhp}(F)\le|T|$.

*Proof.* Cliques and bipartite graphs are perfect. Series-parallel graphs are t-perfect (Boulala–Uhry 1979). Almost bipartite graphs are t-perfect (Fonlupt–Uhry 1982). A t-perfect graph is h-perfect: its clique rows only cut down TSTAB = STAB further, so HSTAB = STAB. Blocks are induced subgraphs, and so are the pieces. By Chvátal's clique-cutset theorem (1975), STAB of a graph glued along a clique is the intersection of the pieces' STABs. Each piece's STAB is cut out by its clique and odd-cycle rows, which are also rows of $F-T$. Induction over the splits and the block tree gives STAB$(F-T)$ = HSTAB$(F-T)$. ∎

**Lean (P9df):** [`Erdos530HPerfectAlmostBipartite`](../../../ErdosSwarm/Erdos530HPerfectAlmostBipartite.lean) checks that almost bipartite graphs are h-perfect (`hPerfect_of_almost_bipartite`); the series-parallel case is still cited.

LK20 used only the first two classes and no splits.

## 2. The check [exact computation]

`mobterm_lk24.py` rebuilds $F$ with `mobterm_lk16.replay_full` (unchanged, counts 2403/3077 asserted), takes $T$ (72 sites, hard-coded, all inside LK20's $T$) and certifies every block of $F-T$ (`mobterm_lk9.blocks`, unchanged). There is no solver in the check path. It finds the clique cutsets itself, asserts each is a clique, and certifies each piece as follows:
- clique: all pairs adjacent;
- bipartite: BFS 2-colouring;
- series-parallel: deleting vertices of degree ≤ 2, and joining the two neighbours of a deleted degree-2 vertex, empties the piece (treewidth ≤ 2);
- almost bipartite: an explicit $v$ with the piece minus $v$ 2-colourable.

Result (log): 362 blocks; 23 edge cutsets and 2 triangle cutsets; pieces are 367 cliques (single edges included), 11 bipartite, 1 series-parallel and 8 almost bipartite. The largest piece is almost bipartite on 1,813 vertices.

## 3. How T was found; what is left

The search code is not part of the check (drafts only). Start from LK20's $T_{\rm BIP}$ (96) and put vertices back in random orders while every block is edge/bipartite/SP/almost bipartite: best 84. Then one pass over the 84, putting $v$ back when the decomposition above still certifies $F-(T-v)$: 72. Each test costs about 18 s, mostly for splitting the large block; the pass took 22 min.

**Sharp reduction (c) [exact computation, search code].** For each of the 66 other vertices of LK20's $T$ that the pass tried and kept, it recorded the smallest uncertified piece that putting $v$ back creates:
- 11 vertices give a **small** uncertified piece: 6, 6, 8, 10, 10, 11, 11, 12, 12, 13 and 13 vertices (sites 20918, 21482, 20136, 12687, 14788, 13078, 13642, 14024, 12505, 14606, 20709). `mobterm_lk7.certify_exact` (weight 1) does not certify any of them as non-h-perfect. So each one is either h-perfect, in which case an exact STAB = HSTAB check on at most 13 vertices would lower the bound by one per vertex (not necessarily jointly), or needs a weighted witness. **[open]**
- The other 55 give an indecomposable piece of 1,788–1,934 vertices that is none of the four classes. Lowering the bound through them needs a stronger certificate for large pieces, for example no odd-$K_4$ subdivision (Gerards–Shepherd), which is not checked here. **[open]**

The pass is greedy and order-dependent, so 72 is not claimed to be the best this method can reach.

No Lean changes. Imported modules (`mobterm_lk16`, `mobterm_lk8`, `mobterm_lk9`, `mobterm_lk20` and their helpers) are unchanged. Out of scope: the lower bound (P9bh, LK23), the value of $c$ (LK16 §4 item 2), the $L=11$ host.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk24.py | cmp - mobterm_lk24.log
```

The run takes about 98 s (measured) at 1.3 GB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
