# MOBTERM_LK16: the L = 10 padded-host run of the k = 11 Möbius core, followed to termination

Erdős #530, BOUND P9ba (t-27ff7b93b1). This note answers [MOBTERM_LK8 §3](MOBTERM_LK8.md) [open] item 1. At $L=10$, rule 1 removes site 13842 at No query 387. What happens after that? Here $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, with $n=2473$ sites, $D=191$, and $G[X]$ having 2,583 edges. Notation is that of MOBTERM_LK3–LK8. [Script](mobterm_lk16.py) · [Run log](mobterm_lk16.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**
- **(a)** The run terminates after **1,194 rule-4 No queries and 70 rule-1 removals**. All 70 removed sites lie in the value range 13842–21291. The final $U\cap X$ has **2,403** of the 2,473 sites. The final graph on $U\cap X$ has **3,077 edges**: 2,464 edges of $G[X]$ plus 613 `4no` edges with both ends in $U$. Its **max degree is 9** $<T_1(10)=10$. **[exact computation + paper proof]**
- **(b)** The final graph on $U\cap X$ is **not h-perfect**. The search finds 42 distinct certified minimal non-h-perfect induced subgraphs ("atoms"), the smallest on 6 vertices with $w\cdot x=7/3>\alpha=2$. None of the 124 clean Lemma F witnesses of MOBTERM_LK9 survives, though. The witnesses that do survive are local atoms created by the `4no` edges, not the global Möbius odd-$K_4$ structure that MOBTERM_LK2 / MOBTERM_TAU6 use. **[exact computation]**
- **(c)** Not needed. The whole run, including the LK8 consistency replay and the Part C host checks, takes 7.1 min (427 s measured, of which the Part W2 atom search is about 5 min) at 1.6 GB peak RSS.

## 1. Extending the replay by rule 1 [paper proof, checked on source]

`reach_fastrefine.refine` tests rule 1 first. If some vertex outside $I$ has degree $\ge T_1$, it calls `remove(v)` on the least such vertex. Part A' asserts the following on the source of `remove`. It deletes $v$ from $U$ and drops all of $v$'s edges, so neighbour degrees fall. It kills every live four-set through $v$. Also, `add_edge` ignores pairs with an end outside $U$.

So, after the Yes phase (MOBTERM_LK8 §1, rerun here as Part C), the only effects on the rule-4 dynamics on $X$ are these:

- No new vertex reaches $T_1$ because of a removal. Rule 1 only ever fires right after a `4no` edge raises two degrees by one each.
- The live four-sets through the removed site disappear. This lowers the loads of the candidate pairs in them. Pairs through $v$ drop to load 0.
- Rules 2, 3 and 5 stay ineligible on $X$. There are no triples, and vertex loads only fall (MOBTERM_LK8 §1).
- Loads only fall, so a pair outside LK8's 5,490 heavy candidates never becomes eligible. Only pool four-sets through candidates affect candidate loads.

When no site has degree $\ge T_1$ and no candidate pair with both ends in $U$ has load $\ge T_4$, no rule is eligible and `refine` stops. At that point the pads are untouched: their degrees and four-sets are as in Part C.

The script implements this in `replay_full`. It is LK8's numpy replay (`lk8.edge_free_pool`, unchanged), plus a pool-by-vertex index and the rule-1 branch: remove the least site of degree $\ge T_1$, drop its edges, and kill its pool four-sets with `np.subtract.at` on the loads.

**Consistency with LK8 [exact computation].** The script first reruns `mobterm_lk8.replay` at $L=10$ (rule 1 ignored) and asserts three things:
- `first_bad` is No query 387 at site 13842.
- That query adds $P=\{13842,17280\}$.
- The new replay's first 387 No queries are identical to LK8's. Event 388 is the removal of 13842 at degree 10.

## 2. The run (Part R) [exact computation]

- **Removal sequence.** It is listed in full in the log, as site, degree at removal and number of No queries before it. Every removal is at degree exactly 10.
  - The first is 13842 after 387 No queries.
  - Then come 14406, 14415, 14424 and 14797 after 430, 433, 437 and 469 No queries.
  - The last are 20345, 21100 and 21291 after 1137, 1171 and 1174 No queries.
- **Termination.** After 1,194 No queries no candidate pair inside $U$ is eligible: the largest live load is 1,597 < $T_4=1600$. No site has degree $\ge 10$.
- **SHA-256 of the No-query sequence:** `0dc57571fa2a869f…` (full hash in the log).
- **Final graph on $U\cap X$.**
  - 2,403 sites and 3,077 edges, with 2,464 of $G[X]$ and 613 `4no` edges.
  - 581 of the 1,194 `4no` edges were lost because an end was removed.
  - Max degree 9. The degree histogram is (1: 14, 2: 1720, 3: 275, 4: 258, 5: 52, 6: 33, 7: 27, 8: 20, 9: 4).
  - The asserts check three things: the final edge set equals $G[X][U]$ plus the surviving `4no` edges, $U=X\setminus$(removed), and max degree < $T_1$.
- **Differences of the No pairs**, in multiples of $D$: $9D$ (472), $2D$ (242), $3D$ (137), $4D$ (112), $18D$ (85), $5D$ (73). This is close to the rule-1-ignored counterfactual of LK8 §2. Removals cut the total from 1,688 No queries to 1,194.

## 3. Is the final graph on U ∩ X h-perfect? (Parts W, W2) [exact computation]

- **Lemma F witnesses die.** `mobterm_lk9.lemma_f_witnesses` is imported unchanged. It routes the 330 MOBTERM_TAU6 Lemma F specs in $G[X]$ and checks them against the 1,194 No edges. **Every one of the 330 contains a No edge**, so none is clean. In any case, a witness through a removed site is not inside $U$. So the global witnesses used for $\tau_{\rm nhp}(G[X])\ge k-1$ do not transfer to this terminal graph as they stand.
- **Local atoms survive.** Part W2 repeats MOBTERM_LK9 Part B's atom search on the final graph itself (`mobterm_lk7.ball`, `certify_exact`, `shrink`, all unchanged):
  - It takes balls of radius 2 and 3, of at most 40 vertices, around each of the 584 ends of surviving `4no` edges.
  - It certifies $w\cdot x>\alpha_w(G[A])$ for $w=1$ with a rational point $x$ checked by `census.check_point`. That point satisfies every clique and odd-cycle inequality, so $G[A]$ is not h-perfect.
  - It shrinks each certified set to a minimal one. Each atom is asserted to lie inside $U$.

  The result is **42 distinct atoms**. The two smallest have 6 vertices ($w\cdot x=7/3>2$), e.g. {14233, 14615, 14997, 15570, 15761, 15952}. Several have 8 vertices ($10/3>3$ or $16/5>3$) or 10 vertices ($13/3>4$). The ten smallest are in the log.

So the leftover core is **not h-perfect**: (C_max) via h-perfection is not available for this terminal graph. What survives is a family of local atoms built from the `4no` edges (the ten smallest lie between sites 13087 and 20127).

## 4. What this leaves [open]

- $\nu_{\rm nhp}$, $\tau_{\rm nhp}$ and $\tau^*_{\rm nhp}$ of this $L=10$ final graph are not computed. They are the analogues of P9aw–P9ay for $L=11$. The 42 atoms give a certified family for such bounds. **[open]** *Update (P9be, [MOBTERM_LK20](MOBTERM_LK20.md)):* $\nu_{\rm nhp}\ge6$, $221/30\le\tau^*_{\rm nhp}$, $8\le\tau_{\rm nhp}\le90$.
- Whether this terminal graph yields any useful value of $c$ is not studied. Removing 70 sites breaks the core argument of MOBTERM_LK2, which needs all of $X$ in $U$. **[open]**
- Out of scope, as the task says: host-independent Δ≤9 (P9az), the L=11 ν/τ/τ* (P9aw–P9ay), and L=11 minimality (P9au).

No Lean changes. Imported modules (`mobterm`, `mobterm_lk3`, `mobterm_lk6`, `mobterm_lk7`, `mobterm_lk8`, `mobterm_lk9`, `reach_fastrefine`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk16.py > /tmp/mobterm_lk16.log
cmp /tmp/mobterm_lk16.log mobterm_lk16.log
```

The run takes about 7 min (427 s measured) at 1.6 GB peak RSS. Timing and progress go to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
