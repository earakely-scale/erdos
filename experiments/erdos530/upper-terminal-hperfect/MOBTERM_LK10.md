# MOBTERM_LK10: L = 11 hosts for the k = 11 Möbius core: a host-independent covering condition on X, and forced odd cycles

Erdős #530, BOUND P9au (t-5322a3496b). This note takes up [MOBTERM_LK6 §3](MOBTERM_LK6.md) item 2 [open]. LK6's padded host reaches $L=11$ with $X\subseteq U$, but only after 187 forced rule-4 No edges $S$. [MOBTERM_LK7](MOBTERM_LK7.md) shows that these edges give $\nu_{\rm nhp}(H)\ge2$. Is there a host with fewer extra edges, or with extra edges that keep the core's properties? Notation is that of MOBTERM_LK3–6: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($|X|=2473$, $D=191$), $G[X]$ is the induced four-relation graph (2,583 edges), $T_1=11$ and $T_4=1936$. [Script](mobterm_lk10.py) · [Run log](mobterm_lk10.log) · [138-edge cover](mobterm_lk10_S138.txt) · [138-edge cover inside $P_X$](mobterm_lk10_S138P.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (b) for the class $\mathcal H_P$ below, and (c) for the class $\mathcal H$ of all hosts.** No new host run is given, so this is not (a).

- **Host-independent condition (N).** Every host whose `refine` run ends with $X\subseteq U$, with no triple ever stored inside $X$ and final graph $H'=G[X]\cup S'$ on $X$, satisfies (N): every pair of $X$ lies in fewer than $T_4$ additive four-sets on $X$ that contain no edge of $H'$. So $S'$ is a cover of the 347 heavy pairs $P_X$ (§1). **[paper proof on the source]**
- **Size.** Every such $S'$ has $|S'|\ge90$ (LP). Exact covers with $|S'|=138$ exist, both over all pairs of $X$ and inside $P_X$. Inside $P_X$, $135\le\min|S'|\le138$. LK6's host uses 187. So fewer extra edges is not ruled out by (N). **[exact computation]**
- **Odd cycles, class $\mathcal H_P$** = hosts as above with $S'\subseteq P_X$ (LK6's host is one). Every such host gives $H'$ **two vertex-disjoint odd cycles**. The reason is that 13 pairs $p=(a,a+2D)$ are forced into every cover inside $P_X$. Each closes the triangle $a,a+D,a+2D$, and $G[X]$ minus that triangle is still non-bipartite. So EP2 §2's "any two odd cycles meet", on which $\nu_{\rm nhp}=1$ rests, fails for every host in $\mathcal H_P$. **[paper proof + exact computation]**
- **Class $\mathcal H$** (any $S'$ on $X$): **[open]**, reduced in §4 to a covering problem with forbidden short odd cycles, with the measured cost.

## 1. Condition (N) [paper proof on the source; Part A checks each fact]

In `reach_fastrefine.refine`, an active four-set dies only in `kill()`. That function is called from three places:

- `add_edge`, for an edge inside the four-set;
- `add_triple`, for a stored triple inside it;
- `remove`, when a vertex of it leaves $U$.

An edge between two vertices of $U$ is never deleted: `adj` shrinks only inside `remove`. The run stops only when `el4` is empty, that is, when every pair has `pair_q < T4`.

Take a host whose run ends with $X\subseteq U$ and in which no triple inside $X$ is ever stored. A four-set $q\subseteq X$ can then die only through an edge of the final graph inside $q$. Every additive four-set on $X$ is also an additive four-set of $C$. So the final `pair_q` of a pair of $X$ is at least the number of $H'$-edge-free additive four-sets on $X$ through it, and (N) follows.

The condition involves $X$ and $H'$ only. Pads, recorded sums and Yes queries enter only through $H'$.

If $H'\supseteq G[X]$, write $S'=E(H')\setminus E(G[X])$. Only the 395 pairs with $\ge T_4$ four-sets on $X$ can violate (N). Of these, $|P_X|=347$ have $\ge T_4$ $G[X]$-edge-free four-sets. Their excesses $x_p=\text{load}-(T_4-1)$ range from 2 to 325 (median 74, total 32,731). Their differences are $9D$ (306 pairs), $2D$ (36), $3D$ (3) and $18D$ (2). The degree condition $\deg_{H'}<T_1$ adds a cap of $10-\deg_{G[X]}(v)$ new edges at each vertex $v$.

## 2. How small can S' be [exact computation]

Let $c_{pe}$ be the number of edge-free four-sets on $X$ containing both $p$ and another pair $e$. Then $c_{pe}\le3$ when $e$ meets $p$: the fourth point of an additive four-set is fixed by three points and a choice among the three pairings. And $c_{pe}\le1$ when $e$ is disjoint from $p$. Adding $e$ kills at most $\min(c_{pe},x_p)$ of the four-sets that $p$ needs killed, and adding $p$ kills all of them. Four-sets killed by two chosen edges are counted twice, so the linear model below is a relaxation, and its optima are lower bounds.

- **LP over all 759,030 pairs** that share a pool four-set with a heavy pair: optimum $89.03$, so $|S'|\ge90$.
- **Relaxed MILP inside $P_X$**, with the degree caps: optimum $135$, so $|S'|\ge135$ for $S'\subseteq P_X$.
- **Exact covers.** The MILP solutions do not satisfy (N) exactly, because of the double counting: one pair stayed at load 1942. Repairing them by adding the lexicographically least pair still at $\ge T_4$ gives two covers that do:
  - `mobterm_lk10_S138.txt`: 138 edges, one pair outside $P_X$, differences $9D$ (116), $2D$ (21) and $1137$ (1);
  - `mobterm_lk10_S138P.txt`: 138 edges, all inside $P_X$.

  For both, the script recounts every load with `mobterm_lk3.edge_free_pair_load`: the worst is 1935. The maximum $H'$-degree is 8.
- **Forced pairs in $\mathcal H$.** If $p\notin S'$, then at most $\mathrm{adj}_p+|S'|$ of $p$'s four-sets die. Here $\mathrm{adj}_p$ is the best total of the $c_{pe}$ over at most $10-\deg(v)$ new edges at each end $v$. So $p\in S'$ whenever $x_p-\mathrm{adj}_p>|S'|$. **52 pairs** lie in every $S'$ with $|S'|\le138$; the largest margin is 277. These 52 pairs alone close no short odd cycle of the kind in §3.

A time-limited relaxed MILP over all 759,030 pairs (HiGHS, 430 s, not part of the script) stopped with dual bound 104 and incumbent 134. So $\min|S'|$ over $\mathcal H$ lies in $[104,138]$ under the relaxation's bound, and in $[90,138]$ by the script alone.

Whether a cover is realised by an actual host (another order of No queries, or edges from Yes queries) is not studied. The bounds above are necessary conditions only.

## 3. Odd cycles [exact computation + paper proof]

**The literal test is vacuous.** All 2,473 vertices of $X$ lie in the one non-bipartite block of $G[X]$, so every vertex lies on an odd cycle of $G[X]$. Hence no odd cycle of any $H'$ misses every odd cycle of $G[X]$. The property that EP2 §2 uses is that any two odd cycles meet. The test below is therefore whether $H'$ has **two vertex-disjoint odd cycles**.

**Class $\mathcal H_P$.** For 16 pairs $p\in P_X$, $x_p$ exceeds $\sum_{e\in P_X,e\ne p}\min(c_{pe},x_p)$. Such a $p$ lies in every cover $S'\subseteq P_X$. Thirteen of them, for example $(18235,18617)$, have the form $(a,a+2D)$ with $a$, $a+D$ and $a+2D$ all in $X$. The pairs $(a,a+D)$ and $(a+D,a+2D)$ are edges of $G[X]$ (difference $D$), so $p$ closes a triangle. For each of the 13, the script checks that $G[X]-\{a,a+D,a+2D\}$ is non-bipartite. That odd cycle stays in every $H'\supseteq G[X]$, so $H'$ has two vertex-disjoint odd cycles.

**The three covers above.** The script lists every triangle and 5-cycle $C$ of $G[X]\cup S'$ through an $S'$-edge such that $G[X]-V(C)$ is non-bipartite:

| cover | $\lvert S'\rvert$ | such $C$ | with one $S'$-edge |
|---|---:|---:|---:|
| LK6's $S$ | 187 | 238 | 26 |
| `S138P` (inside $P_X$) | 138 | 171 | 22 |
| `S138` (all pairs) | 138 | 164 | 21 |

Two vertex-disjoint odd cycles do not by themselves give $\nu_{\rm nhp}\ge2$, because odd cycles are h-perfect. What fails is the proof of $\nu_{\rm nhp}=1$ (EP2 §2). For LK6's $S$, MOBTERM_LK7 shows $\nu_{\rm nhp}\ge2$ directly. For the 138-edge covers, $\nu_{\rm nhp}$ is not computed. **[open]** Follow-up: [MOBTERM_LK17](MOBTERM_LK17.md) (P9bb) shows $2\le\nu_{\rm nhp}(H')\le44$ for both covers.

## 4. What remains: class H [open], reduced

For hosts with arbitrary $S'$ on $X$ (still $H'\supseteq G[X]$, no triple inside $X$), the question reduces to this:

> Is there an $S'$ satisfying (N) and the degree caps such that $G[X]\cup S'$ has no two vertex-disjoint odd cycles? At least, can $S'$ contain no $S'$-edge set of a triangle or 5-cycle $C$ with $G[X]-V(C)$ non-bipartite?

For $S'\subseteq P_X$ the answer is no (§3). The 13 forced triangle pairs give a short proof (a lazy-cut run of the relaxed MILP, which forbids the bad short cycles found, also turns infeasible after one round, in 12 s). Over all pairs, one relaxed MILP solve with 759,030 binaries did not close its gap (104 vs 134) in 430 s. A lazy-cut search would need that solve repeated, plus an exact (non-relaxed) cover check per round. Hosts that store triples inside $X$ (rule-5 Yes queries at a vertex of $I$) are outside both classes. No useful count bounds what triples can do here. With the final table at $L=11$ (`mobterm.thresholds(11,'final')` gives $T_2=22$, $T_3=968$), the naive count through a pair is $21\cdot3+2\cdot967=1997$ four-sets, more than the largest excess (325). It is not even a hard bound, since one rule-5 Yes adds all its triples through `add_triple` before `el2`/`el3` act, so `pair_t` can pass $T_2-1$ mid-step. So triples could in principle stand in for edges at every pair. This class is not studied.

No Lean changes. Imported modules (`mobterm`, `mobterm_lk`, `mobterm_lk3`, `mobterm_lk4`, `reach_fastrefine`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy (HiGHS) installed:

```sh
python3 -IB mobterm_lk10.py > /tmp/mobterm_lk10.log
cmp /tmp/mobterm_lk10.log mobterm_lk10.log
```

The run takes about 2 min (113 s measured) at 1.2 GB peak RSS (`/usr/bin/time`). The script refuses to run under `-O`, reads the two cover files, writes nothing, and ends with `ALL CHECKS PASSED`.
