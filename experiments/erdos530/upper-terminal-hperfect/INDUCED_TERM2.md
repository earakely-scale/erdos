# INDUCED_TERM2: F(a,b) is a terminal component for every odd 5 ≤ a ≤ b, at an explicit level (Erdős #530, BOUND P5d, t-cfe2458a53)

This follows up [INDUCED_TERM.md](INDUCED_TERM.md) §3, "All pairs [open]". The refiner is the accepted `reach_fastrefine.refine`, unchanged. The terminal properties are those of [terminal/NOTES.md §1](../upper-marginal-sharp/terminal/NOTES.md). [Script](induced_term2.py) · [Log](induced_term2.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Answer: option (a), for both placement families [paper proof].** Take any odd $5\le a\le b$, either INDUCED_B's two-sum, two-length placement or INDUCED5's $\{1,4,13\}$ placement (for INDUCED5, $b\ge7$), and either threshold table. Let $L(a,b)$ be the least $L\ge4$ satisfying condition (1) below. At that level, the refiner run on the host of §1 does the following. It answers one rule-4 "Yes" per label, removes nothing and stops. Its terminal graph is $F(a,b)$ on the placement's own sites, as one component, plus disjoint pad edges and one isolated dummy. Every $L\ge L(a,b)$ works as well, and §4 bounds $L(a,b)=O((a+b)^{2/3})$ in closed form.

The theorem (§3) holds for **any** finite core $X\subset\mathbb Z$ with any finite list of sum and length labels. $F(a,b)$ enters only through two cited facts: the placements induce $F(a,b)$ for all odd pairs (INDUCED_B and INDUCED5, both [paper proof]), and $\Delta(F(a,b))=3$.

**What changed from INDUCED_TERM.** Its recorded pairs had low parts $7^i$ and its pads used untranslated Sidon indices. That proof does not transfer to large cores. For instance, recorded high digits $-1-2=-3$ allow a four-set made of three recorded sites and one core site once the core reaches the scale $7^3$. Here the recorded pairs carry base-5 high digits and the pads use MOBTERM_LK's translated indices, so every four-set falls into one of a few explicit shapes (§2).

## 1. Construction

**Input.** A core $X$ of $n$ distinct integers with $W=\max|x|$. Labels $c_1,\dots,c_K$, each a sum $(R,s)$ or a length $(T,d)$ with $d\ge1$, and pairwise distinct as labels. $\Lambda=\max$ of the label values; here every label value is positive and $|s|\le\Lambda$. A pair of $X$ carries a label if its sum equals $s$, or its distance equals $d$. $G[X]$ is the graph of pairs carrying at least one label, with maximum degree $\Delta$. Let $\mathrm{single}_c$ be the number of $X$-pairs carrying $c$ and no other label. Let $r_s$ and $r_d$ be the largest multiplicities of a sum and of a positive difference over unordered pairs of $X$, and $R=r_s+r_d$.

**At level $L$** with thresholds $T_1,\dots,T_5$ (ordinary: $L,L,L^2,L^2,L^3$; final: $L,2L,8L^2,16L^2,1024L^3$):
- **Pads.** $m_c=(T_4-\mathrm{single}_c)_+$, $m=\sum_cm_c$. Take MOBTERM_LK's indices $t_j=h+e_j$ with $e_j=2pj+(j^2\bmod p)+1$, $0\le j<m$, $p$ the least prime $\ge m$, and $h=\max e_j$. Set $B=4(W+\Lambda)+1$. Assign one index to each pad, in label order. A sum-$s$ pad is $(s-Bt,\,Bt)$ and a length-$d$ pad is $(Bt,\,Bt+d)$. $H$ is the largest $|y|$ over $X$ and the pads.
- **Recorded pairs.** $A=\lfloor L^{16}/(4\cdot5^{K-1})\rfloor$ and $f_i=-5^{i-1}A$. The pair for a sum label is $(f_i,\,s-f_i)$ and for a length label $(f_i,\,f_i+d)$. $I$ is the union of the $K$ pairs.
- **Dummy.** One site $\delta=L^{16}-1+f_K$, so that $\max C-\min C=L^{16}-1$. The run is on $C+\text{shift}\subset[1,L^{16}]$ with $\max=L^{16}$. Additive quadruples and the lexicographic order are translation invariant.

**Condition (1).**
$$\Delta<T_1,\qquad R<T_4,\qquad (n-1)R<3T_5,\qquad 4(H+\Lambda)<A. \tag{1}$$

## 2. Lemmas [paper proof]

A four-set means four distinct sites $y_1+y_2=y_3+y_4$.

**Lemma 1 (high digits).** Write each non-dummy site as $\varepsilon\,5^{i-1}A+\lambda$. Here $\varepsilon=0$ and $\lambda=y$ on $X$ and the pads. A recorded site of pair $i$ has $\varepsilon=-1$, $\lambda=0$ (first site), or $\varepsilon=+1$, $\lambda=s$ (sum), or $\varepsilon=-1$, $\lambda=d$ (length). Then $|\lambda|\le H+\Lambda<A/4$. In a four-set without the dummy, the signed sum of the four $\lambda$'s has magnitude $<A$. So $\sum_ic_i5^{i-1}=0$, where $c_i$ is the signed digit sum of pair $i$'s sites in the four-set, and $|c_i|\le2$. Base-5 uniqueness with digits in $[-2,2]$ gives $c_i=0$ for every $i$. So the four-set contains no site or both sites of each recorded pair. A sum pair (digits $\mp1$) has both sites on one side, and a length pair (digits $-1,-1$) has them on opposite sides.

**Lemma 2 (what a recorded pair sees).** Two recorded pairs $i\ne j$ never share a four-set. Two sum pairs would need $s_i=s_j$; a sum pair with a length pair puts three sites on one side; two length pairs give $d_i+d_j=0$ or $d_i=d_j$. So a four-set with a recorded site consists of one recorded pair $i$ and two sites $z,z'$ from $X$ or the pads, with $z+z'=s_i$ or $|z-z'|=d_i$. Write $z=Bu+v$, with $u=0,\ |v|\le W$ on $X$, and $u=\pm t$, $|v|\le\Lambda$ on a pad. Since $|v_z\pm v_{z'}\mp(\text{label})|\le2W+3\Lambda<B$, the digits satisfy $u_z+u_{z'}=0$ (sum) or $u_z=u_{z'}$ (length). Each index belongs to one pad. So $\{z,z'\}$ is an $X$-pair carrying $c_i$, or a pad of label $c_i$. A pad carries only its own label, since its other invariant is at least $2B-\Lambda>\Lambda$. Consequences:
- The live load of recorded pair $i$ is the number of its completions not yet edges: at least $\mathrm{single}_{c_i}+m_{c_i}\ge T_4$ until it is queried. Its initial load $x_{c_i}+m_{c_i}$ is at least $T_4$.
- A pair (recorded site, non-recorded $z$) has load at most 2: $z'$ is $s-z$, or $z\pm d$. A pair of recorded sites from different pairs has load 0.

**Lemma 3 (the dummy).** $\delta\ge3\cdot5^{K-1}A-1$. In a four-set $\delta+y=y'+y''$, the left side is $\ge2\cdot5^{K-1}A-1$, because $y\ge f_K$. The right side is at most $5^{K-1}A+5^{K-2}A+2(H+\Lambda)$ (the two largest non-dummy sites; $A+H+\Lambda$ if $K=1$). That is smaller, by (1). So $\delta$ lies in no four-set.

**Lemma 4 (pads; MOBTERM_LK §2 verbatim).** The $t_j$ are Sidon and lie in $[h+1,2h]$. In a four-set of $X\cup$pads, the remainders $v$ have signed sum $<B$, so the signed digits $u$ cancel. Each pad index that occurs therefore occurs with both signs, so the four-set contains **both** sites of that pad. Once pads are edges, every four-set touching a pad contains an edge.

## 3. Theorem [paper proof]

*Under (1), the run takes $K$ rule-4 "Yes" steps on the recorded pairs, in the order $c_K,c_{K-1},\dots,c_1$, then stops. $F=I$, nothing is removed, and the terminal edge set is $E(G[X])\cup\{\text{pads}\}$.*

Induct over the steps. Before the query of $c_i$, the edges are the $X$-pairs and pads carrying an already-queried label, and no triple is stored, because triples come only from rule-5 "Yes". Degrees are at most $\Delta<T_1$ on $X$, 1 on pads and 0 on records and the dummy. So rules 1–3 are ineligible. The smallest site of $U$ is $f_i$, below every non-recorded site. By Lemma 2, the only eligible pair with first element $f_i$ is $f_i$'s recorded pair: the others have load $\le2<T_4$. That pair is the lexicographically first eligible pair, and it is initially eligible as the refiner's `s4` scan requires. Rule 4 has priority over rule 5. The pair lies in $I$, so rule 4 records it and inserts its live completions: exactly the label-$c_i$ $X$-pairs and pads that are not yet edges. Recording kills only four-sets through the recorded sites.

After $K$ steps, $U=X\cup\text{pads}\cup\{\delta\}$, and the live four-sets are the edge-free four-sets of $U$. By Lemmas 3 and 4, these lie inside $X$. A pair $\{a,b\}\subset X$ has at most $(r_s-1)+(r_d-1)<R$ completions: a pair with sum $a+b$, or with difference $|a-b|$. A vertex lies in at most $(n-1)R/3$ of them, since each is counted by its 3 pairs through the vertex. By (1), rules 4 and 5 are ineligible, so the run stops. $G[X]=F(a,b)$ is connected, so it is one component.

**(T0), (T2), (T5).**
- (T5): each label-$c$ edge has the sum or length of the recorded pair of $c$, which lies in $F+F$ or $(F-F)_+$.
- (T0): $|U|=n+2m+1\le n+2KT_4+1\le24L^8$, using $n<3T_5+1$ from (1), $K\le4$ and $L\ge4$. $|F|=2K\le12|C|/L$ because a label class has at least $T_4\ge L^2$ completions, hence at least $T_4$ distinct sites.
- (T2): there are at most $nT_5/4$ edge-free four-sets (vertex loads are $<T_5$). This is $\le24L^{11}=Q_4$ when $n\le96L^8/T_5$. Under the ordinary table that follows from $n<3L^3+1$. Under the final table it is the extra requirement $n\le3L^8/128$. The §4 bound implies it, since $n\le(2048L^3)^{1/2}\le3L^8/128$ for $L\ge4$, and each row asserts it.

The script asserts all three on every row. (T2′), (T3) and (T4) are not re-checked here, as in INDUCED_TERM §3.

## 4. A closed form for $L(a,b)$ [paper proof]

Since $r_s\le n/2$ and $r_d\le n-1$, we have $R\le 3n/2-1$. With $K\le4$, $m\le4T_4$. Bertrand gives $p\le2m$, so $e_j\le2pm\le4m^2$ and $\max t\le2h\le8m^2$. Every pad site then has $|y|\le B\cdot8m^2+\Lambda$, and $B\le5(W+\Lambda+1)$.
- **Ordinary table.** $m\le4L^2$, so $4(H+\Lambda)\le2^{12}(W+\Lambda+1)L^4$. This is $<A$ (note $A\ge L^{16}/500-1$) once $L^{12}\ge2^{21}(W+\Lambda+1)$.
- **Final table.** $m\le64L^2$, so $4(H+\Lambda)\le2^{20}(W+\Lambda+1)L^4$. This is $<A$ once $L^{12}\ge2^{29}(W+\Lambda+1)$.

Both placements satisfy $W+\Lambda+1\le5(a+1)(b+1)$. For INDUCED_B, with $m'=(b-1)/2$: $\Lambda=(3m'+2)a+2$ and every site is at most $(3m'+1)a+2$, so $W+\Lambda+1\le3ab+5$. For INDUCED5, $\Lambda=13$ and the sites span at most $13(a-3)/2+13(b-5)/2+6$, so $W\le6.5(a+b)$. With $n=a+b+2$ and $\Delta=3$, condition (1) holds at every
$$
L\ \ge\ \max\Bigl(4,\ \sqrt{3n/2},\ (n^2/2)^{1/3},\ \bigl(2^{21}\cdot5(a+1)(b+1)\bigr)^{1/12}\Bigr)\quad\text{(ordinary)},
$$
$$
L\ \ge\ \max\Bigl(4,\ \sqrt{3n/32},\ (n^2/2048)^{1/3},\ \bigl(2^{29}\cdot5(a+1)(b+1)\bigr)^{1/12}\Bigr)\quad\text{(final)}.
$$
The second and third terms give $R<T_4$ and $(n-1)R<3T_5$. So $L(a,b)=O((a+b)^{2/3})$. The script computes the exact least level by searching (1), not from this bound. It also asserts that the searched level is at most the bound.

## 5. Exact rows [exact computation]

`induced_term2.py` builds the host at the level the search gives, for six new pairs with $a+b>42$ under the ordinary table and two of them under the final table. It asserts the lemmas directly on the four-sets of $C$:
- every four-set with a record is one recorded pair plus a completion of its label;
- competing record loads are $\le2$;
- $I$ is Sidon;
- the dummy is beyond reach: $\delta+\min C>2\max$.

It then runs the unchanged refiner and asserts:
- the query order, $F=I$, no removal, `steps` $=K+1$;
- the terminal edge set, every edge tagged `4yes` by the recorded pair of a label it carries;
- one component, pads of degree 1, the dummy of degree 0;
- every edge-free four-set inside $X$, max pair load $\le R<T_4$ and $3\cdot$max vertex load $\le(n-1)R<3T_5$;
- (T0), (T1), (T2), (T5).

| Placement | $(a,b)$ | table | $L(a,b)$ | $n$ | $W$ | $R$ | $\lvert C\rvert$ | end pair / vertex load | $T_4$ / $T_5$ |
|---|---|---|---|---|---|---|---|---|---|
| INDUCED_B | (21,23) | ordinary | 9 | 46 | 695 | 35 | 609 | 26 / 147 | 81 / 729 |
| INDUCED_B | (25,27) | ordinary | 9 | 54 | 977 | 41 | 601 | 32 / 218 | 81 / 729 |
| INDUCED_B | (31,41) | ordinary | 12 | 74 | 1862 | 61 | 1,085 | 49 / 453 | 144 / 1,728 |
| INDUCED5 | (21,23) | ordinary | 9 | 46 | 240 | 48 | 443 | 28 / 158 | 81 / 729 |
| INDUCED5 | (27,29) | ordinary | 11 | 58 | 318 | 63 | 671 | 42 / 300 | 121 / 1,331 |
| INDUCED5 | (33,45) | ordinary | 14 | 80 | 461 | 91 | 1,099 | 68 / 721 | 196 / 2,744 |
| INDUCED_B | (21,23) | final | 9 | 46 | 695 | 35 | 10,329 | 26 / 147 | 1,296 / 746,496 |
| INDUCED5 | (21,23) | final | 7 | 46 | 240 | 48 | 4,661 | 28 / 158 | 784 / 351,232 |

Every row passes every assertion. On each row the end loads stay well below the proof's bounds $R$ and $(n-1)R/3$. Under the ordinary table, the vertex clause $(n-1)R<3T_5$ is the binding one on these rows. Under the final table, the separation clause $4(H+\Lambda)<A$ is.

## 6. Scope and what stays open

- **Reachability [open].** Out of scope, as in the task: whether the preceding stages produce these final-refinement inputs, or full-chain reachability from $[1,M]$ (P8h's kind of question). **Update (P5g):** [REACHIND3.md](REACHIND3.md) shows the preceding ordinary stage (at $\ell=L^2$, $M=L^{16}$) is idle and passes $C$ on unchanged: [paper proof] for every final-table host at $L\ge11$ (any core, via REACHIND2's lemma with no stray four-sets), [exact computation] on all eight rows here; other $F(a,b)$ hosts at $L\le10$: **update (P5i)** [REACHIND5.md](REACHIND5.md) sweeps them all; criterion (2) holds on all but 921 INDUCED5 level-8 hosts, which stay [open]. Full-chain reachability stays [open].
- **Levels.** $L(a,b)$ is the least level for *this* construction under (1). It is not claimed minimal for the refiner. INDUCED_TERM's rows use a different host.
- **Option (b)** does not arise: no pair fails.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B induced_term2.py | cmp - induced_term2.log     # ~5 min wall, peak RSS ~13.6 GB (the final-table INDUCED_B row dominates)
```
Standard library, plus scipy through `induced_term` → `mobterm` → `ep` at import. It imports the accepted refiner `reach_fastrefine.py`, `induced.py`, `induced_b.py`, `induced5.py` and `induced_term.rels`, with nothing copied. Deterministic, timings on stderr only, and it refuses to run without assertions. `python3 -B induced_term2.py INDUCED5:21,23:ordinary` runs one row. `induced_term.py` and its log are unchanged.
