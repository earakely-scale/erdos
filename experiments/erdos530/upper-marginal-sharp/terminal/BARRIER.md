# A label-class bound on disjoint record-edge atoms for Erdős #530 (BOUND P1, partial)

**Result [paper proof].** Fix either threshold table. Let $T_3$ and $T_4$ be its rule-3 and rule-4 cutoffs: $T_3=T_4=L^2$ for the ordinary table, and $T_3=8L^2$, $T_4=16L^2$ for the final table. Take a terminal graph $G$ on the live set $U$ of a final refinement run. Suppose $G$ has $t$ vertex-disjoint induced subgraphs that are not h-perfect, and each of them contains an induced three-vertex path whose two edges are record edges, case (b) of (T5). This holds in particular when every edge of the atom is a record edge, as in every layout of DENSITY. Let $r$ be the number of pairs of $F$ whose sum or difference witnesses one of these path edges. Then

$$ t\;\le\;9r^2\,\bigl(T_4+2\Delta+2(T_3-1)\bigr), $$

where $\Delta<L$ is the maximum degree. At $L=\lceil m^{1/8}\rceil$ this gives $t\le306\,r^2L^2$ for the final table and $t\le45\,r^2L^2$ for the ordinary table, with $L^2\le4m^{1/4}$. So $t=o(m)$ whenever $r=o(m^{3/8})$, and $t=O(m^{1-\delta})$ whenever $r=O(m^{3/8-\delta/2})$. Here $r\le|F|/2+|F|^2/4$ in general, and $r\le|F|/2$ when rule 5 never answers Yes (§1).

This improves the fixed-pool bound of [DENSITY](DENSITY.md#paper-proof-the-fixed-pool-bound) (entry 49928), which needs $r=o(m^{5/16})$, by replacing its Cauchy–Schwarz step with the termination of rules 3 and 4. cx-north-wren stated this per-label cap in thread entry 50513. This note writes out the proof and checks it on DENSITY's replays.

**[open] It does not reach the general question.** The record budget (T0) allows $|F|$ up to $12n/L$, so $r$ can be far above $m^{3/8}$. DENSITY already uses $r=\Theta(m^{1/2})$. The exact check below shows that DENSITY meets the per-label cap with equality, so the obstruction lies in the number of labels (§4), not in the cap.

## 1. [paper proof] Labels

Every non-h-perfect graph contains an induced three-vertex path, because a graph without one is a disjoint union of cliques, and such a graph is h-perfect. Pick one such path $u-v-w$ in each atom, with both edges record edges, so $u$ and $w$ are distinct and nonadjacent. The $t$ endpoint pairs $\{u,w\}$ are pairwise disjoint live nonedges.

By (T5)(b), each record edge $xy$ has a witnessing pair $\{f_1,f_2\}\subseteq F$ with $x+y=f_1+f_2$ (sum type) or $|x-y|=|f_1-f_2|$ (difference type). Consequently $y=s-x$ for a witnessed sum $s$, or $y=x\pm d$ for a witnessed difference $d$. With $\sigma$ witnessed sums and $\delta_F$ witnessed differences there are at most $\kappa=\sigma+2\delta_F\le3r$ step maps. Composing two steps from $u$ gives $w=c-u$ (exactly one reflection) or $w=u+c$ (zero or two reflections). Hence the endpoint pair carries the label $(\text{sum},c)$ with $u+w=c$, or $(\text{diff},|c|)$ with $|w-u|=|c|$. At most $K\le\kappa^2\le9r^2$ labels occur.

The witnessing pairs come from the rule table. A rule-4 Yes edge is the complement of the queried pair in an additive four-set, so its witness is the queried pair, and there are at most $|F|/2$ such pairs. A rule-3 Yes at $v$ inserts $\{a,b\}$ for a stored triple $\{v,a,b\}$. That triple was stored by a rule-5 Yes at some $v'$ from an additive four-set $\{v',v,a,b\}$, so its witness is $\{v',v\}$, with both vertices recorded. There are at most $|F|^2/4$ such pairs. In a run where rule 5 never answers Yes, no triple is ever stored and rules 2 and 3 never fire, so $r\le|F|/2$.

## 2. [paper proof] The per-label cap

**Lemma 2.** Let $P_0,P_1,\dots,P_{n-1}$ be the disjoint endpoint pairs with one label. Then $n-1\le\operatorname{act}(P_0)+\operatorname{cross}(P_0)+\operatorname{trip}(P_0)\le(T_4-1)+2\Delta+2(T_3-1)$.

*Proof.* For each $i\ge1$, $P_0\cup P_i$ is an additive four-set inside $U$. A common sum gives $u_0+w_0=u_i+w_i$. A common difference $c=w_0-u_0=w_i-u_i$ gives $u_0+w_i=u_i+w_0$. The four points are distinct since the pairs are disjoint, and different $i$ give different four-sets. Every such four-set is in one of three cases.
- *It contains an edge.* Both pairs are nonedges, so the edge joins $P_0$ to $P_i$. The two vertices of $P_0$ have at most $2\Delta$ neighbours together, and each neighbour lies in at most one $P_i$. So this happens for at most $\operatorname{cross}(P_0)\le2\Delta$ values of $i$.
- *It is edge-free and was killed by a triple.* The refiner kills a four-set only when one of its vertices is removed, when an edge is inserted on one of its pairs, or when a triple inside it is stored. Edges between live vertices are never deleted. So an edge-free four-set inside $U$ is dead only through a triple $\theta$ inside it. A stored triple is dropped only when one of its vertices is removed or an edge is inserted inside it. Neither happened to $\theta$, so $\theta$ is still stored at termination. It has three of the four points, so it contains a vertex of $P_0$ and a vertex of $P_i$, and different $i$ give different triples. At termination rule 3 is ineligible, so each vertex of $P_0$ lies in at most $T_3-1$ stored triples. This case covers at most $\operatorname{trip}(P_0)\le2(T_3-1)$ values of $i$.
- *Otherwise it is active and contains the pair $P_0$.* At termination rule 4 is ineligible for every pair of $U$, so $P_0$ lies in at most $\operatorname{act}(P_0)\le T_4-1$ active four-sets. $\square$

These are the refiner's own update rules (`kill`, `add_edge`, `add_triple`, `remove` in [the accepted refiner](reach_fastrefine.py)), and they are the same for both tables. Only the values of $T_3$ and $T_4$ depend on the table. Summing Lemma 2 over the $K$ labels gives the result. The steps use (T1) for $\Delta<L$, (T5) for the witnesses, and the termination of rules 3 and 4. They use neither (T2) nor rule 5's threshold $V$.

Entry 50513 gives the same triple term $2(B-1)$. The proof above adds the step that the killing triple is still stored at termination.

Lean: [Erdos530LabelClass](../../../../ErdosSwarm/Erdos530LabelClass.lean) checks Lemma 2 (`card_label_class_le`) and the packing bound $(|S|+2|D|)^2(T_4+2\Delta+2(T_3-1))$ for edges with sum in $S$ or length in $D$ (`card_packing_le_of_isStopped`), both for any graph with the listed fields of the stopped state (`IsStopped`); the refiner itself, that its terminal graphs satisfy these fields, and the count of witnessing pairs $r$ are not Lean-checked.

## 3. [exact computation] DENSITY's replays meet the cap

[barrier_check.py](barrier_check.py) builds DENSITY's hosts with `density.make_host` and runs the accepted refiner. It asserts that every edge is a rule-4 Yes edge, so no triple was ever stored and $\operatorname{trip}=0$. It takes the first induced three-vertex path in every non-clique component, and composes the two (T5) steps of each path from the recorded pair that `origin` names. For every label class it checks that each $P_0\cup P_i$ is additive, that $\operatorname{cross}(P_0)\le2\Delta$, and that $n-1\le\operatorname{act}(P_0)+\operatorname{cross}(P_0)$. Here act is the exact count of edge-free four-sets inside $U$ through $P_0$. The script also asserts $\operatorname{act}<T_4$ for every pair, $K\le\kappa^2$, and $t\le K(T_4+2\Delta)$.

| Replay | $t$ | $\lvert U\rvert$ | $\lvert F\rvert$ | $r$ | $K$ | largest class | slack | $K(T_4+2\Delta)$ | $9r^2(T_4+2\Delta)$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $L=6$, ordinary, 1 pool, W₅ | 36 | 216 | 20 | 10 | 1 | 36 | 0 | 46 | 41,400 |
| $L=7$, ordinary, 1 pool, W₅ | 49 | 294 | 20 | 10 | 1 | 49 | 0 | 59 | 53,100 |
| $L=6$, ordinary, 2 pools, W₅ | 72 | 432 | 40 | 20 | 2 | 36 | 0 | 92 | 165,600 |
| $L=6$, ordinary, helpers, W₅ | 35 | 230 | 20 | 10 | 1 | 35 | 0 | 46 | 41,400 |
| $L=7$, ordinary, helpers, W₅ | 48 | 308 | 20 | 10 | 1 | 48 | 0 | 59 | 53,100 |
| $L=6$, ordinary, helpers, S1 | 35 | 341 | 26 | 13 | 1 | 35 | 0 | 44 | 66,924 |

The values of $t$, $|U|$, $|F|$ and $r$ agree with the rows of [density.log](density.log). In every class the slack $\operatorname{act}(P_0)+\operatorname{cross}(P_0)-(n-1)$ is $0$: a pool's $T$ wheels share one label, there are no cross edges, and each $P_0$ has exactly $n-1$ active four-sets. A negative control lowers the cap by one and fails as expected.

Run in this directory with the Python standard library. It takes about 6 seconds.

~~~sh
python3 -IB barrier_check.py > /tmp/erdos530-barrier.log
cmp barrier_check.log /tmp/erdos530-barrier.log
~~~

## 4. [open] Where a denser host could exist

Lemma 2 is tight on DENSITY, where $t=kT_4$ (or $k(T_4-1)$ with helpers) comes from $K=k$ labels with full classes. So any improvement must bound the number $K$ of label classes of size about $T_4$. A host with $t\ge cm$ needs $K\gtrsim cm/T_4=\Theta(m^{3/4})$ such classes. The label count allows that once $r\gtrsim m^{3/8}$, and (T0) allows up to $|F|/2\le144m/L$ rule-4 pairs alone. The two constraints left are the following.
- **(T2) does not bind.** A class of $n$ pairs without cross edges spans $\binom n2$ edge-free additive four-sets. So $K$ full classes need about $tT_4/2$ edge-free four-sets, which (T2) caps at $Q_4=24mL^3$. That gives only $t\le48mL^3/T_4$, which is above $m$.
- **Span.** DENSITY's span bound and DENSITY3 cap $K$ for Sidon-placed block layouts. A host with $\Theta(m^{3/4})$ distinct full labels outside such layouts is exactly the open case. A bound here would need to show that $K$ disjoint families of $T_4$ pairs, each family with a common sum or difference, cannot all fit in $[1,M]$ with $|U|\le24m$ unless $K=o(m/L^2)$. No such bound is proved here.

Thread entry 50513 also reports an $O(m^{3/4})$ bound for isolated components in one residue class modulo $R$. This note does not reproduce that bound.
