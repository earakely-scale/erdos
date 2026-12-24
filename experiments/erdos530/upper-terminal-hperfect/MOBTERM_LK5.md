# MOBTERM_LK5: the L = 11 stored triples cannot be produced for the k = 11 Möbius core

Erdős #530, BOUND P9an (t-c0553bc3d2). This note answers [MOBTERM_LK4 §3](MOBTERM_LK4.md) [open] item 1: can a host at $L\le11$ produce, through rule-5 Yes queries of `reach_fastrefine.refine`, the stored triples on $X$ that MOBTERM_LK4 §1 needs? Notation is that of MOBTERM_LK3 and MOBTERM_LK4. Here $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($n=2473$, $D=191$), and $G[X]$ is the induced four-relation graph (2,583 edges). [Script](mobterm_lk5.py) · [Run log](mobterm_lk5.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b): no host exists at $L=11$ in which $X$ survives with final graph $G[X]$, whatever triples it stores.** The reason is about timing, not about budgets: a triple is stored only at a rule-5 query, and rule 5 is queried only when $\mathrm{el}_4=\emptyset$. But each of the 347 pairs of $X$ that lie in at least $T_4(11)=1936$ edge-free four-sets on $X$ keeps at least $T_4$ active four-sets until the first triple is stored. So such a pair is in $\mathrm{el}_4$ at that moment, and no rule-5 query can happen first. The triples of MOBTERM_LK4 (`mobterm_lk4_triples_L11.txt`, or any other triple set) therefore arrive too late to make rule 4 ineligible on $X$. The realizability question of MOBTERM_LK4 §3 item 1 is settled in the negative, without looking at the sites $v$. **[paper proof + exact computation]**

## 1. The argument [paper proof]

Hypotheses: a run of `refine(C, I, 11, table="final")` ends with $X\subseteq U$, and the edges on $X$ at the end are exactly $E(G[X])$. These are the hypotheses of MOBTERM_LK3 §3 and MOBTERM_LK4.

Facts about `refine` (Part A of the script checks each of them on the source):

1. `add_triple` has exactly one call site, in the `if el5:` branch. The main loop tests `el1, el2, el3, el4, el5` in this order, and each branch ends in `continue`. So the rule-5 branch runs only when $\mathrm{el}_1=\dots=\mathrm{el}_4=\emptyset$, and before the first rule-5 query the triple set is empty.
2. A four-set $q$ dies (`kill`) only through `remove` of a vertex of $q$, through `add_edge` on a pair inside $q$, or through `add_triple` of a 3-subset of $q$. `pair_q` only decreases, and $\mathrm{el}_4$ gains no member after it is initialised. A pair $P$ is in $\mathrm{el}_4$ exactly while `pair_q[P]` $\ge T_4$.
3. Edges are only ever added, and `adj` loses an edge only when an endpoint is removed. Since $X\subseteq U$ at the end, every edge ever added between two vertices of $X$ is still there at the end, so it lies in $E(G[X])$.

Now let $P$ be a pair of $X$ that lies in at least $T_4$ four-sets $q\subseteq X$ containing no edge of $G[X]$. Up to the first rule-5 query, such a $q$ is alive. Its vertices are never removed, since they are in $X$. No edge is ever added inside it, by fact 3. No triple exists yet, by fact 1. So `pair_q[P]` $\ge T_4$ and $P\in\mathrm{el}_4$ throughout that time, and by fact 1 the first rule-5 query never comes while such a $P$ exists. Since `refine` stops only when every $\mathrm{el}_i$ is empty, rule 4 must eventually be queried at $P$. A Yes records both vertices of $P$, so they leave $U$, against $X\subseteq U$. A No adds the edge $P$. But $P$ lies in an edge-free four-set, so $P\notin E(G[X])$, against fact 3. Either way the hypotheses fail.

So any host at level $L$ with these hypotheses needs **every** pair of $X$ to lie in fewer than $T_4(L)$ edge-free four-sets on $X$, exactly as without stored triples (MOBTERM_LK3 §3). Stored triples never lower a rule-4 load on $X$ in time. This holds for every $L$ and for both threshold tables, since the argument uses only the order of the rules.

## 2. The numbers [exact computation]

Part C recounts the pairs, with `mobterm_lk3.heavy_pairs` and `mobterm_lk3.edge_free_pair_load` imported unchanged. At $L=11$, 395 pairs of $X$ lie in $\ge T_4=1936$ four-sets on $X$. Of these, **347** lie in $\ge 1936$ edge-free four-sets (from 1,937 up to 2,260, the most at $\{18808,20527\}$). These numbers agree with MOBTERM_LK4 §1 (largest excess $325=2260-1935$). One such pair is enough for §1, so $L=11$ is excluded on this core.

At $L=10$, MOBTERM_LK4 §2 measured 4,639 pairs with $\ge T_4(10)=1600$ edge-free four-sets on $X$. With §1 this also excludes $L=10$ (and all lower levels, since $T_4$ decreases and the edge-free counts do not change). That count was measured there and is not rerun here. **[exact computation, MOBTERM_LK4 §2]**

Part B is a dynamic check of fact 1 that does not edit the module. On 200 random dense hosts ($25\le n\le45$, ordinary table, $L\in\{3,4,5\}$), `refine` is traced with `sys.settrace`. At each of the 6,005 calls of `add_triple`, the script checks that $\mathrm{el}_4$ is empty and that every pair has fewer than $T_4$ active four-sets.

## 3. What remains [open]

- The stored-triple route of MOBTERM_LK4 is closed for this core and this $G[X]$ at every level. The remaining routes to $L\le11$ change the hypotheses: a different final graph on $X$ (more edges inside $X$, which then have to satisfy the (T5) origin check of `refine`), or a different core. **Taken up in [MOBTERM_LK6](MOBTERM_LK6.md):** the $L=11$ padded host continues with 187 rule-4 No edges (exempt from (T5)) and terminates with $X\subseteq U$ and $H=G[X]+187$ edges, max degree 8. Whether the core argument holds on $H$ is [open] there.
- MOBTERM_LK4 §3 item 2 (four-sets leaving $X$) is out of scope here. It is also moot for this $G[X]$, since §1 already fails inside $X$.
- MOBTERM_LK3's $L=12$ host (no stored triples) is unchanged.

No Lean changes. Imported modules (`ep2`, `mobterm`, `mobterm_lk`, `mobterm_lk3`, `mobterm_lk4`, `reach_fastrefine`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by `ep2`):

```sh
python3 -IB mobterm_lk5.py > /tmp/mobterm_lk5.log
cmp /tmp/mobterm_lk5.log mobterm_lk5.log
```

The run takes about 2 min (111 s measured) at 94 MB peak RSS (`/usr/bin/time -v`). Time and RSS go to stderr, not into the log. It refuses to run under `-O`, and it ends with `ALL CHECKS PASSED`. The random hosts of Part B use a fixed seed, so two runs give identical logs.
