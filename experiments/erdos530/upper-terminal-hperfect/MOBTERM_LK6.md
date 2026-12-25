# MOBTERM_LK6: rule-4 No edges give an L = 11 host for the k = 11 Möbius core, with final graph H ⊋ G[X]

Erdős #530, BOUND P9ao (t-763f1642b0). This note answers [MOBTERM_LK5 §3](MOBTERM_LK5.md) [open] item 1: can a final graph $H\supsetneq G[X]$ on $X$, whose extra edges pass `refine`'s origin rules, make $L=11$ work for EP2's eleven-row core? Notation is that of MOBTERM_LK3–5. Here $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($n=2473$, $D=191$), and $G[X]$ is the induced four-relation graph (2,583 edges). [Script](mobterm_lk6.py) · [Run log](mobterm_lk6.log) · [Extra edges $S$](mobterm_lk6_S_L11.txt) (187 lines, in query order, SHA-256 `8c569961…dd0bd`)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (a), for the host-side conditions (i) and (ii).** No new host is needed. The padded host of MOBTERM_LK §1, built at $L=11$, does not stop after its four Yes queries, which is why MOBTERM_LK3 §3 excluded it. It goes on with **187 rule-4 No queries at pairs of $X$**, each adding one `4no` edge, and then terminates with $X\subseteq U$. Its final graph on $X$ is $H=G[X]\cup S$ with $|S|=187$ and $|E(H)|=2770$. **[exact computation + paper proof]**

- (i) In $H$, every pair of $X$ lies in at most **1,931** $H$-edge-free four-sets on $X$, below $T_4(11)=1936$. This is recounted with `mobterm_lk3.edge_free_pair_load` on $H$.
- (ii) Each edge of $S$ is a rule-4 No at the pair that `refine` queries next. $X\cap I=\emptyset$, so every such query is a No. `4no` edges are exempt from the (T5) origin check (`if tag not in ('2no', '4no')`). The maximum degree in $H$ is **8 < $T_1$ = 11**, so rule 1 never fires on $X$.

What is **not** shown is that the downstream Möbius-core argument (the $\nu_{\rm nhp}$ and $\tau_{\rm nhp}$ transfer of MOBTERM_LK2 §3 / MOBTERM_TAU6 §4) applies to $H$. $H$ has 30 triangles where $G[X]$ has none, and the transfer's lower bound uses $G[X]$ itself (§3). **[open]**

MOBTERM_LK5 §1 is not contradicted. It assumed that the final graph on $X$ is exactly $G[X]$. Its rule-4 No branch ("$P\notin E(G[X])$, against fact 3") is the branch taken here, and that branch is consistent once $H\ne G[X]$ is allowed.

## 1. The rule-4 phase [paper proof + exact computation]

**Facts about `refine` (Part A checks each on the source).** A rule-4 query at a pair $P\not\subseteq I$ runs `add_edge(*P, tag='4no')` and nothing else. The (T5) check at the end skips edges tagged `2no` or `4no`. Rule 1 is tested before rule 4, and a vertex outside $I$ that reaches degree $\ge T_1$ is removed (`remove(v)`).

**State after the four Yes queries (Part C).** The script builds the padded host at $L=11$ with `mobterm_lk3.host_indices` and `mobterm_lk.separated_host`, all imported unchanged. It has 5,161 pad pairs, $|C|=12804$, and $4H=4.9\cdot10^{13}<A=3.8\cdot10^{15}$. It then runs MOBTERM_LK3's checks at $L=11$:

- `check_pad_quads`: of 138,846,345 four-sets of $U$, none that touches a pad is edge-free.
- `check_queries`: the four recorded pairs are, in turn, the lexicographically least eligible pairs, and each inserts exactly its class of $T_4=1936$ designated edges.
- $X\cap I=\emptyset$ and $|I|=8$.

So after the fourth Yes, the active four-sets are exactly the four-sets on $X$ with no edge of $G[X]$. No triples are stored, every degree is at most $4$, and the pads and the dummy lie in no active four-set. This is the argument of MOBTERM_LK3 §2, with the same checks rerun at $L=11$.

**Replay (Part B).** Loads only decrease, so only the 395 pairs of $X$ that lie in $\ge T_4$ four-sets on $X$ can ever be eligible. The script indexes the 699,526 edge-free four-sets through them. It then repeats the following: take the lexicographically least pair with $\ge T_4$ live four-sets (this is `refine`'s choice `s4[i4]`, since the shift preserves order), add it as an edge, and kill every live four-set through it. While this runs, rules 1–3 stay ineligible: no triples exist and degrees stay $\le8$. So `refine` makes exactly these queries in this order.

- 347 pairs are eligible at the start. After **187** No queries, none is. The other 160 drop below $T_4$ as a side effect.
- The differences of $S$ are $9D=1719$ (159 edges), $2D=382$ (26) and $3D=573$ (2). The first query is $\{-21286,-19567\}$ and the last is $\{21673,23392\}$.
- 205 sites get new edges, at most 5 per site (for example 19190, 19381, 19763). The maximum degree in $H$ is 8.

**Termination.** After the replay, $\mathrm{el}_4=\emptyset$, as just shown. Rules 2 and 3 have no triples. Rule 5 is ineligible: a site of $X$ lies in at most 420,057 four-sets on $X$, below $T_5(11)=1{,}362{,}944$, and no other site lies in an active four-set. So the run ends with $F=I$, $U=C\setminus I$, and final graph $H$ plus the 5,161 disjoint pad edges and the isolated dummy. The full refiner is not run, as in MOBTERM_LK3 (the query certificate and the replay certify the run).

## 2. Terminal estimates at L = 11 with H [exact computation]

Part C also checks MOBTERM_LK3 §2's inequalities (T0)–(T4) at $L=11$, with $N_U=12796\le130L^2=15730$ and $J=12L^2=1452$. The all-pairs sum multiplicity is 505, so $2\cdot505+3\le J$. The nonedge sum multiplicity in $H$ is 504. Four differences have nonedge multiplicity $+1>J$. For each, MOBTERM_LK3's matching bound (`seed_loss_matching` on $H$) brings the independent-seed multiplicity below $J$:

| $d$ | pairs $\{x,x+d\}$ | greedy matching in $H[V(P)]$ | seed bound |
|---:|---:|---:|---:|
| 382 | 1562 | 822 | 1151 |
| 573 | 1462 | 769 | 1077 |
| 1719 | 1776 | 1027 | 1262 |
| 3438 | 1453 | 932 | 987 |

So the (T3) seed bound holds. The remaining inequalities of MOBTERM_LK3 §2 are asserted at $L=11$.

## 3. What remains [open]

1. **Downstream on $H$.** The transfer $\nu_{\rm nhp}=1$, $\tau_{\rm nhp}=10$ (MOBTERM_LK2 §3, MOBTERM_TAU6 §4) is proved for the terminal graph whose $X$-part is $G[X]$. With $H$ it does not carry over as written. $\nu_{\rm nhp}=1$ rests on EP2 §2 (any two odd cycles of the core meet), and $H$ has 30 triangles where $G[X]$ has 0. The lower bound $\tau_{\rm nhp}\ge10$ uses "$G[X]-T$ is an induced subgraph of $\Gamma-T$". With $H$ in place of $G[X]$ that is false, because h-perfection is not monotone under adding edges. So $\nu_{\rm nhp}(H)$ and $\tau_{\rm nhp}(H)$ have to be recomputed (MOBTERM_TAU5's hitting-set search and an h-perfection check on $H$) before this $L=11$ host gives anything for $c$. **Update (P9aq):** [MOBTERM_LK7](MOBTERM_LK7.md) shows $\nu_{\rm nhp}(H)\ge2$ (a clean border odd-$K_4$ plus a 14-vertex atom made by $S$), so the transfer fails. It also gives $\tau_{\rm nhp}(H)\le97$.
2. **Minimality.** For this host, $S$ is forced, since `refine` is deterministic. Whether some other host (other pads, other recorded sums) reaches $L=11$ with fewer extra edges, or with $H=G[X]$ plus edges that keep the core's properties, is not studied. **Update (P9au):** [MOBTERM_LK10](MOBTERM_LK10.md) shows that every host ending with $X\subseteq U$, no triple inside $X$ and final graph $H'=G[X]\cup S'$ on $X$ (so $H'\supseteq G[X]$) needs $S'$ to cover the 347 heavy pairs ($|S'|\ge90$; exact 138-edge covers exist). The bound $|S'|\ge90$ needs only (N), which $H'\cup G[X]$ also satisfies, so it holds without $H'\supseteq G[X]$. Every cover inside those pairs gives $H'$ two vertex-disjoint odd cycles. Arbitrary $S'$ is still [open].
3. **$L\le10$.** Not run. MOBTERM_LK4 §2 found 4,639 eligible pairs at $L=10$, against $T_1(10)=10$, so the degree constraint will be much tighter there. **Taken up in [MOBTERM_LK8](MOBTERM_LK8.md):** at $L=10$ this host fails. Rule 1 removes core site 13842 at No query 387, so $X\not\subseteq U$.

No Lean changes. Imported modules (`ep2`, `mobterm`, `mobterm_lk`, `mobterm_lk2`, `mobterm_lk3`, `mobterm_lk4`, `reach_fastrefine`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by `ep2`):

```sh
python3 -IB mobterm_lk6.py > /tmp/mobterm_lk6.log
cmp /tmp/mobterm_lk6.log mobterm_lk6.log
sha256sum mobterm_lk6_S_L11.txt   # 8c569961fe2db85589b4abc69efa2efc89bdb697f43dce506d8e6f66637dd0bd
```

The run takes about 2.6 min (156 s measured) at 2.5 GB peak RSS (`/usr/bin/time`). Time and RSS go to stderr. The script refuses to run under `-O`, ends with `ALL CHECKS PASSED`, and rewrites `mobterm_lk6_S_L11.txt` in the current directory.
