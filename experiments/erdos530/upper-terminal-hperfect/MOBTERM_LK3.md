# MOBTERM_LK at k = 11, level 12

Erdős #530, BOUND P9ad (t-b231ffa8ba). This note answers the [open] item in [MOBTERM_LK2 §4](MOBTERM_LK2.md): does the level-12 host work for EP2's eleven-row core? It uses the notation of [MOBTERM_LK](MOBTERM_LK.md) and MOBTERM_LK2. [Script](mobterm_lk3.py) · [Run log](mobterm_lk3.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (a) [paper proof + exact computation].** Yes, $L=12$ works. Here $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, with $n=|X|=2473$ and $D=191$. MOBTERM_LK §1's padding is built at the prescribed level $L=12$ and not at the first level that passes rule (1). The final refiner gives four Yes queries and no deletions. Its terminal graph is the induced four-relation graph on $X$ (2,583 edges), plus 6,633 disjoint pad edges and one isolated dummy. In MOBTERM_LK's proof, rule (1)'s vertex test is used only as an upper bound on loads. Here the exact loads replace it. One more estimate fails in its stated form at $L=12$: the (T3) difference bound $r_d+1\le J$. It is replaced by an independent-seed bound (§2). **No level $L\le11$ works for any host whose terminal graph restricts to the induced graph on $X$**, unless stored triples kill the edge-free four-sets of §3. So this is not only a limit of the rule-(1) route.

The transfer of MOBTERM_LK2 §3 is unchanged: $\nu_{\rm nhp}=1$, $\tau^*_{\rm nhp}=38881/10648$ and $\tau_{\rm nhp}=10$ hold on this smaller host too. The other components are again single edges and one isolated vertex.

## 1. The host and the query certificate [exact computation; paper proof from MOBTERM_LK §§2–3]

At $L=12$ the final table gives $T_1,\dots,T_5=12,24,1152,2304,1769472$ and $A=\lfloor12^{16}/12\rfloor=15407021574586368$.

| $k$ | $L$ | $n$ | pad pairs | $B$ | $\lvert C\rvert$ | $4H$ vs $A$ |
|---:|---:|---:|---:|---:|---:|:-:|
| 11 | 12 | 2473 | 6633 | 115141 | 15748 | $8.1\cdot10^{13}<A$ |

The pads per class are 1,879 (sum 0), 1,879 (sum 5), 2,104 (length 1) and 771 (length 191). Together with the core's 425, 425, 200 and 1,533 edges, each class has exactly $T_4=2304$ designated pairs (asserted). The shift is 61628086298345816 and the dummy is at $12^{16}$.

`mobterm_lk3.py` imports `mobterm`, `mobterm_lk` and `mobterm_lk2` unchanged. `host_indices` is `choose_level`'s body without the search. It is asserted to reproduce `choose_level`'s $B$ and indices at $L=13$. The script then calls these unchanged checks at $L=12$:

- `check_record_exceptions`, `check_band` and `separated_host`: the recorded-sum exceptions, the Sidon band of translated indices, every pad's digit, remainder and class, $4\max|X\cup\text{pads}|<A$, the shift and the dummy bound.
- `check_pad_quads`: an independent sort of all pair sums of $U$ ($N_U=15740$). It finds 141,966,249 four-sets, which is exactly $132{,}728{,}403$ on $X$, plus $3{,}199{,}893$ mixed, plus $6{,}037{,}953$ pad-only. So every four-set touching a pad contains a designated edge.
- `check_queries`: every completion of every two recorded sites. The four recorded pairs are, in turn, the lexicographically first eligible pairs, and each inserts exactly its class of 2,304 edges. Afterwards no four-set contains a recorded site.

The script also asserts the structure of the terminal graph. Its edges on $X$ are exactly the induced four-relation graph: the set equals $\{\{a,b\}\subseteq X:$ `mobterm.relation` nonempty$\}$, recomputed independently. The pad edges are vertex-disjoint and avoid $X$. $U$ is $X$, the pad endpoints and the dummy. The maximum degree is $4<T_1$, and the dummy has degree 0.

## 2. Exact loads in place of rule (1) [paper proof + exact computation]

**Rules 4 and 5 at termination.** After the fourth query, an active four-set is an edge-free four-set on $U$. If it touches a pad it contains a pad edge (§1), and the dummy lies in no four-set. So the active four-sets lie on $X$. Their numbers through a pair or a site are at most the numbers of *all* four-sets on $X$ through it. These maxima are computed exactly by `mobterm_lk2.exact_pair_load` and `exact_vertex_loads`:
$$
\max_{\text{pair}} = 2269 < T_4(12)=2304,\qquad \max_{\text{site}} = 420{,}057 < T_5(12)=1{,}769{,}472 .
$$
Rule (1) uses $R=2281$ and $(n-1)R/3=1{,}879{,}544$ only as upper bounds for these two numbers. With the exact values, the rest of MOBTERM_LK §3 goes through word for word. Rule 1 is ineligible since the degree is at most $4<12$. Rules 2 and 3 have no stored triples. Rules 4 and 5 are ineligible. So the run stops after four Yes queries with the terminal graph of §1.

**Terminal estimates (T0)–(T4) [paper proof + exact computation].** `check_terminal_estimates` cannot be called unchanged, because it asserts $\max(r_d,4)+1\le J=12L^2=1728$, and $r_d=1776$ here. The maximum is at $d=1719=9D$, and none of these 1,776 pairs is an edge. The script asserts every other inequality of that function at $L=12$, with $N_U=15740\le130L^2=18720$ and $2\max(r_s,4)+3=1013\le J$. The script asserts that the all-pairs bound fails. In MOBTERM_LK §4, (T3) bounds multiplicities inside an *independent* seed $S$. With digit zero, only core pairs inside $S$ count, so $r_d$ may be replaced by the largest number of difference-$d$ pairs of $X$ inside an independent set:

- For $d\ne9D$, the largest multiplicity among nonedge pairs of $X$ is 1,562 (at $d=382$).
- For $d=9D$, let $P$ be the 1,776 pairs $\{x,x+9D\}\subseteq X$, and let $M$ be a greedy matching of 1,028 graph edges inside $V(P)$. An independent $S$ misses an endpoint of each edge of $M$, which gives 1,028 distinct missed vertices of $V(P)$. Each pair of $P$ has two vertices, so at least $\lceil1028/2\rceil=514$ pairs of $P$ are not inside $S$. Hence the multiplicity is at most $1776-514=1262$.

So every independent seed has positive-difference multiplicity at most $\max(1562,1262,4)+1=1563\le J$, and (T3) holds. **[exact computation, remark]** HiGHS (`scipy.optimize.milp`) gives the exact maximum at $d=9D$ as 840. Its optimal $S$ is replayed: it is independent and has exactly 840 pairs. The upper bound rests on HiGHS's optimality claim, and the proof above does not use it.

## 3. Levels $L\le11$ [exact computation + paper proof]

At $L=11$, $T_4=1936$. Exactly 395 pairs of $X$ lie in at least 1,936 four-sets on $X$. The script enumerates, for each of these pairs, the four-sets on $X$ through it that contain no edge of the induced four-relation graph. The maximum is at
$$
\{18808,\ 20527\}\quad(\text{difference }9D,\ \text{a nonedge}):\qquad 2260\ \text{edge-free four-sets on }X\ \ge T_4(L)\ \text{for every }L\le11 .
$$
Consider any final-table run at $L\le11$ that ends with $X\subseteq U$ and the induced four-relation graph on $X$. If its stored triples kill fewer than $2260-T_4(L)+1$ of these four-sets, this pair is eligible for rule 4, so the run has not terminated. That is a contradiction. In particular this holds for MOBTERM_LK's padded hosts, which store no triples. **[open]** The script does not rule out hosts at $L\le11$ whose earlier rule-2/3 queries store triples killing at least 325 of these four-sets (at $L=11$) while leaving $G[X]$ induced. ([MOBTERM_LK4](MOBTERM_LK4.md), P9ai: the rule-2/3 budgets do not exclude this. An explicit set of 14,503 edge-free triples on $X$ keeps every vertex below $T_3(11)$ and every pair below $T_2(11)$, and it leaves every pair of $X$ in fewer than $T_4(11)$ live four-sets on $X$. Whether a run produces such triples stays [open].) So $L\le11$ is excluded for every route that keeps $G[X]$ induced with no stored triples, not only for the rule-(1) route.

## 4. Scope

- MOBTERM_LK's rule (1) still picks $L=13$, and MOBTERM_LK2's $L=13$ host is unchanged. This note adds the $L=12$ host alongside it.
- **[open]** As before, whether the earlier covering stages supply this final-refinement input stays open ([MOBTERM_LK §5](MOBTERM_LK.md)).
- As at $k=9,11$, the full refiner `reach_fastrefine.refine` is not run. The query certificate and the four-set count certify the outcome (MOBTERM_LK §§2–3).
- No Lean changes.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -B mobterm_lk3.py > /tmp/mobterm_lk3.log
cmp /tmp/mobterm_lk3.log mobterm_lk3.log
```

Two full runs took 135 s and 136 s wall time (host load about 8), with a peak RSS of 3.8 GB. Their outputs were byte-identical. The timing and RSS line goes to stderr. The run ends with `ALL CHECKS PASSED`, and it refuses to run under `-O`.
