# Final-refinement terminal graphs for every odd Möbius width

**Theorem [paper proof].** For every odd integer $k\ge3$, let $X$ be the explicit EP4 placement of the square Möbius grid $M(k,k)$. Put $K=91k^2$ and
$$L_0(k)=\left\lceil 8(K+1)^{2/3}\right\rceil.$$
At every integer level $L\ge L_0(k)$ there is a container $C\subseteq[1,L^{16}]$ and an eight-site Sidon target $I\subset C$ for which the final-table refiner answers four rule-4 queries Yes and terminates. Its graph is the disjoint union of a translate of $G[X]$, single pad edges and one isolated vertex. It satisfies (T0)–(T5). On the **whole terminal graph**,
$$\nu_{\rm nhp}=1,\qquad (k-1)/2\le\tau_{\rm nhp}\le k-1.$$
Here $\nu_{\rm nhp}$ is the maximum number of vertex-disjoint minimal non-h-perfect induced subgraphs, and $\tau_{\rm nhp}$ is the minimum number of vertices meeting them all. The cutoff is $O(k^{4/3})$. The finite checks below give much smaller working levels.

## 1. Checking the two arithmetic hypotheses [paper proof]

In EP4 a site has magnitude $3D+Dy+c$, with $D=13k$, $1\le c\le D-2$, and $1\le y\le7k-4$. In particular $4D<|x|<7kD=K$. The sums are 0 and 5 and the lengths are 1 and $D$. Each core edge belongs to exactly one of the four classes. Equal-sign sites cannot realize a small sum, and opposite-sign sites are more than $D$ apart. [EP4 §§1–2](EP4.md)

Use the same centred records and translated pad indices as in [MOBTERM_LK §§1–3](MOBTERM_LK.md). Two checks there used EP2's particular $D$ and lower radial bound. We verify both on the EP4 sites.

1. **Sidonicity of the target.** Let $A=\lfloor L^{16}/12\rfloor$. The four record pairs are $(-A,A)$, $(-2A-7,2A+12)$, $(-3A-49,-3A-48)$ and $(-4A-343,-4A-343+D)$. By the digit separation in §2 below, equality of two pair sums first forces equality of their $A$ coefficients. MOBTERM_LK §3 enumerates the 36 pair sums including repetitions. The only positive integral lengths at which two can coincide are $1,252,253,254,282,283,287,288,331,336$. None is divisible by 13.
2. **A third record cannot give an unintended complement to a query.** A record pair has one small invariant (its sum or its length). Matching this invariant with one other record and one unrecorded site is impossible by the $A$ coefficient. For the two length records the other invariant is a sum with coefficient $-6$ or $-8$, absent from all single sites apart from the dummy, which belongs to no four-set. For the sum-zero record a third record at coefficient $\pm2$ could match length $2A$ only with $z=-7$ or $12$. For the sum-five record a third record at coefficient $-4$ could match length $4A+19$ only with $z=-324$ or $D-324$. These four sites are absent. For $k\ge7$, $4D>\max(324,D)$, so all four are inside the empty central interval. At $k=3,5$ the only candidates beyond that interval are negative. To check them, write a negative bridge magnitude as $3D+DT_r+b-2$, where $b=W_q$ for $q>r$ or $b=X_0+5(k-1)/2$ for even $r$, as in EP4 §1. Substitution gives the entire short list below.

| $k$ | negative-site magnitudes at most 324 | magnitudes to exclude from that list |
|---:|---|---|
| 3 | 180, 247, 319 | 324, 285 |
| 5 | 301 | 324, 259 |

Pad magnitudes exceed $\max(324,D)$ at every width since their spacing $B=4(W+D)+1$ has $W=\max_{x\in X}|x|>4D$ and $D\ge39$, and their offsets have magnitude at most $D$. The recorded sites thus meet both hypotheses on the original EP4 coordinates.

## 2. Padding, level and termination [paper proof]

For each class with $x_c$ core edges add $m_c=(16L^2-x_c)_+$ pads. Write $m=\sum_c m_c$. As in MOBTERM_LK, use the translated Erdős–Turán indices $t_j=h+e_j$ where $e_j=2pj+(j^2\bmod p)+1$ for $0\le j<m$, $p$ is the least prime at least $m$, and $h=\max e_j$ (zero for no pads). At scale $Bt_j$ put one pair $(-Bt_j,Bt_j)$, $(5-Bt_j,Bt_j)$, $(Bt_j,Bt_j+1)$ or $(Bt_j,Bt_j+D)$ in its assigned class. Complete the centred container with the records and the dummy $L^{16}-4A-344$. Translating by $4A+344$ places its extremes at $1$ and $L^{16}$.

Here are the estimates needed to apply the padding proof with the new radial bound. Let $n=|X|$, let $r_s,r_d$ be the largest unordered sum and positive-difference multiplicities of distinct core sites, and put $R=r_s+r_d$. As $n\le2K+1$, $r_s\le n/2$ and $r_d\le n$, we have $R\le3(K+1)$ and $(n-1)R\le6(K+1)^2$. At $L\ge L_0(k)$ these give $R<T_4=16L^2$ and $(n-1)R<3T_5=3072L^3$. For the record scale put $H=\max(W,343+D,2Bh+D)$. We have $B\le6(K+1)$ and $343+D\le2K$. Since $m\le64L^2$, Bertrand's bound gives $p\le128L^2$ and $2h\le 4p^2\le 2^{16}L^4$. Thus $H\le 2^{19}(K+1)L^4$, and $L^{12}\ge8^{12}(K+1)^8>2^{25}(K+1)$ gives $4H<A$. In particular the four low parts of a sum equality cannot carry into the $A$ digit. The dummy exceeds the sum of the largest two other sites minus the smallest, $7A+355$, since $A>699$.

The translated positive indices are Sidon and lie in $[h+1,2h]$. In an additive four-set on core and pad sites the $B$ digits must cancel, because four signed remainders have magnitude less than $B$. The interval excludes two positive indices equalling one, and Sidonicity fixes the multiset in a two-against-two equality. Every index present then occurs twice, giving its designated pad edge. A four-set disjoint from all final edges consequently lies entirely on $X$. Its pair and vertex loads are bounded by $R$ and $\lfloor(n-1)R/3\rfloor$ respectively. The first bound counts completions by a pair of the same sum or absolute difference, and the second counts each four-set through a vertex three times. [MOBTERM_LK §2](MOBTERM_LK.md)

Each intended pair sees exactly the core and pad pairs of its class by digit separation and §1. There are at least $T_4$ of these. Every competing pair containing a record has load at most 21. Indeed, one record alone cannot cancel its high digit, and two records alone can cancel only if they form an intended pair. For a record with an unrecorded site choose another record, or for two records from different classes choose a third record. Each of at most seven choices gives at most three completions. Each intended pair precedes every pair of unrecorded sites. The lexicographic rule therefore takes the four intended pairs in order of length $D$, length 1, sum 5 and sum 0. Earlier classes preserve later complements because their edges are distinct and avoid all records. Rule 1 stays ineligible since the final maximum degree is 4, rules 2 and 3 have no triples, and rule 4 precedes rule 5. At the end both remaining load tests are strict. This gives the claimed components, the degree bound (T1) and the record origin (T5) of every edge. [MOBTERM_LK §3](MOBTERM_LK.md)

For (T0)–(T4) the transfer of MOBTERM_LK §4 uses just $N_U=n+2m+1\le130L^2$, $2\max(r_s,4)+3\le12L^2$ and $\max(r_d,4)+1\le12L^2$, all following from the bounds on $n,m,r_s,r_d$ above. The sum-zero matching has size at least $T_4$, giving the record allowance in (T0). For (T2) use $N_U T_5/4$, and for (T2′) use $N_U^2$ ordered progressions. The (T3) multiplicity bound follows from the disjoint digit ranges for a pad-index difference, a single index, and a sum of indices. The excess is at most $\binom{N_U}2$, and (T4) allows all $N_U^2$ incidences to be discarded at these parameters. The same sufficient inequalities are checked individually at the smaller levels below. [MOBTERM_LK §4](MOBTERM_LK.md) · [Definitions of (T0)–(T5)](../upper-marginal-sharp/terminal/NOTES.md)

## 3. Packing and hitting numbers [paper proof]

EP4's induced odd subdivision has no two disjoint odd cycles. Its column witnesses are non-h-perfect by EP3C, and any set of at most $(k-3)/2$ vertices misses a row-pair loop and two columns, hence misses a witness. Each such witness contains a minimal obstruction, and each minimal obstruction contains an odd cycle because bipartite graphs are h-perfect. These facts give the lower hitting bound and the packing equality. Conversely, $k-1$ sites suffice by the triangle-free Möbius-host upper bound. Every minimal non-h-perfect induced subgraph lies in one component, since both the stable-set polytope and the clique and odd-cycle constraints factor over components. A single edge and an isolated site are h-perfect. Thus the minimal obstructions on the whole terminal graph are exactly those on the translated core. This gives the theorem and carries over the fractional bound $k(k-1)/(2(2k-1))\le\tau^*_{\rm nhp}\le k/2$ as well. [EP2 §2](EP2.md) · [EP4 §4](EP4.md) · [EP3C §4](EP3C.md) · [MOBTERM_TAU §4](MOBTERM_TAU.md) · [FRACCOVER §4](FRACCOVER.md)

**[open]** Can the covering stages starting at the full interval supply containers with this all-width obstruction? The construction prescribes the input to the final refinement. Reachability through earlier stages is a separate condition. [REACHMOB](REACHMOB.md)

## 4. Finite checks [exact computation]

The checker reconstructs each core from the accepted EP4 formulas, verifies its induced edge set, and applies the accepted translated-pad construction. It enumerates all completions involving a pair of records, checks the lexicographically first eligible pair and its full inserted edge set at each step, and counts equal pair sums over the entire terminal vertex set. The latter count equals the core count plus the mixed and pad-only four-sets containing a designated edge. The load and terminal-estimate inequalities certify termination. [Checker](ep4term.py) · [Deterministic log](ep4term.log)

| $k$ | $D$ | $L$ | core sites | pad edges | pair load bound | vertex load bound |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 39 | 7 | 219 | 2911 | 186 | 13516 |
| 5 | 65 | 7 | 641 | 2475 | 561 | 119680 |
| 7 | 91 | 9 | 1283 | 3859 | 1202 | 513654 |
| 9 | 117 | 12 | 2145 | 6999 | 2062 | 1473642 |

Run from this directory using Python and the SciPy stack required by the imported checkers.

```sh
python3 -B ep4term.py > /tmp/ep4term.log
cmp /tmp/ep4term.log ep4term.log
```

Two full checker runs took 2 min 9 s and 2 min 25 s, each with peak RSS below 4.37 GiB. Their outputs matched the saved log byte for byte. Running with assertions disabled exits with an error.

At $k=3,5$ the checker also passes the shifted input to the unmodified accepted refiner, checks the order of the eight recorded sites, and compares every terminal vertex, edge and origin. At $k=7$ a separate full replay reached its 13 GiB address-space limit while constructing the quadruple list (64 s, peak RSS 12.77 GiB). The $k=9$ terminal set alone already has 265,163,991 quadruples. Storing even their 72-byte CPython tuples would exceed the machine’s 15.25 GiB of RAM. For both larger widths the exact query and terminal-load certificates above verify the output independently of a full replay.

**Context [cited].** Phal–Gemini give an upper bound below $\sqrt N$ for the underlying guaranteed Sidon-subset problem (Formal Conjectures PR 8984). Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$ (arXiv:2605.03181). The earliest proof of $2/(3\sqrt3)$ in the supplied references is the sidon-palomar report dated 3 October 2026. Park gives a further proof (Zenodo 10.5281/zenodo.24528338).
