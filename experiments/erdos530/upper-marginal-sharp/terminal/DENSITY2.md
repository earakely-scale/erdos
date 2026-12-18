# One-block wheel pools with quadratic positions for Erdős #530

**[paper proof]** Let $m=\sqrt M$ and $L=\lceil m^{1/8}\rceil$. For either threshold table, for the census's lexicographic order of ties, and for every sufficiently large $M$, there is a host $C\subseteq[1,M]$ and a Sidon target $I\subseteq C$ whose final refinement returns

$$ t=\Theta\!\left(m^{19/24}(\log m)^{-1/3}\right) $$

isolated five-wheels. The packing in [DENSITY](DENSITY.md) gives $\Theta(m^{3/4})$. The copies of a pool share one block. Their positions come from a compressed Erdős–Turán set that has bounded additive energy but is not Sidon. Each copy therefore meets $O(L)$ times more four-sets, which is what the vertex threshold allows.

**[open]** The construction is proved only for the lexicographic order of ties. Whether a host at these parameters can give $t\ge cm$ disjoint obstructions is still open.

## [paper proof] Quadratic positions

Fix an odd prime $p$, an integer $Y\ge1$, and $K=2\lfloor(2p-2)/Y\rfloor+1$. For $0\le i<p$ put $c_i=Yi+\rho_i$ with $\rho_i=i^2\bmod p$. Equal values are kept once, and every statement below counts index pairs, so it also holds for any set of distinct values.

**Lemma 1.** For all integers $s$ and $\delta\ne0$ and every index $a$:

1. at most $2K$ ordered pairs $(e,f)$ satisfy $c_e+c_f=s$;
2. at most $K$ ordered pairs $(e,f)$ satisfy $c_e-c_f=\delta$;
3. at most $K-1$ unordered pairs $\{e,f\}$ with $e\ne f$ satisfy $c_e+c_f=2c_a$;
4. at most $2(K-1)$ ordered pairs $(b,c)$ with $c\ne a$ satisfy $c_a+c_c=2c_b$.

*Proof.* (1) Fix one solution $(a,b)$. Any other solution satisfies $Y\kappa=(\rho_e+\rho_f)-(\rho_a+\rho_b)$ with $\kappa=i_a+i_b-i_e-i_f$. The right side lies in $[-(2p-2),2p-2]$, so $\kappa$ takes at most $K$ values. For each $\kappa$, both $i_e+i_f$ and $i_e^2+i_f^2\bmod p$ are fixed. As $p$ is odd, $\{i_e,i_f\}$ is then the root pair of a fixed quadratic over $\mathbb F_p$, and indices below $p$ are determined by their residues. (2) The same argument fixes $i_e-i_f$ for each of the $K$ values of $\kappa$. If $i_e-i_f\ne0$, the residue of $i_e+i_f$ is $(i_e^2-i_f^2)/(i_e-i_f)$, so the pair is unique. If $i_e=i_f$, then $c_e-c_f=0$. (3) Here $\kappa=0$ gives $i_e+i_f=2i_a$ and $i_e^2+i_f^2\equiv2i_a^2$, hence $(i_e-i_f)^2\equiv0$ and $e=f=a$. Each of the other $K-1$ values of $\kappa$ gives at most one root pair. (4) Write $i_c=2i_b-i_a-\kappa$. For $\kappa\ne0$, the condition $\rho_a+\rho_c-2\rho_b=Y\kappa$ is a quadratic congruence in $i_b$ with leading coefficient $2$. Again $\kappa=0$ forces $c=a$. $\square$

Take $Y=\lceil2p/g\rceil$ for an integer $g\ge1$. The largest position is below $(Y+1)p\approx2p^2/g$, against about $2p^2$ for $Y=2p$. When $2p\ge g^2+g$, $K=2g-1$. The positions are not 3-AP-free. Lemma 1(3) counts the progressions through a centre, and these determine the dummy count below.

## [paper proof] One pool in one block

Let $D=(0,1,3,7,15,31)$ with the wheel on the first five sites in cyclic order and the hub last, as in DENSITY. A site is $63\pi+D_x$ for a position $\pi$ and an offset label $x$. Offset sums are below $63$, and $D$ is a Sidon set including doubles. Hence four distinct sites form an additive four-set exactly when their positions satisfy $\pi_1+\pi_2=\pi_3+\pi_4$ and the two pairs carry the same multiset of offset labels.

Let $T$ be the fourth threshold and $V$ the fifth. Put $h=2(K-1)$ and $w=T-h$. The **record positions** are $c_0,\dots,c_9$, one per wheel edge. When $Y>162$ they form a Sidon set with doubles, since $Y(i+j-k-l)=k^2+l^2-i^2-j^2$ has absolute value at most $162$ for indices below ten. All other used positions are values $c_i$, $i\ge10$, above $2c_9$. Use $10h$ of them for **dummies**, $h$ per edge, and $w$ for **wheels**. A record or dummy position for an edge $\{x,y\}$ carries the two sites with labels $x,y$, and a wheel position carries all six. The target $I$ is the set of the 20 record sites. Two sums in $I$ agree only for equal position sums, hence for the same two record positions. Two different records have different lengths, so $I$ is Sidon.

Classify a four-set by its positions. In a **rectangle**, $\{\pi_1,\pi_2\}=\{\pi_3,\pi_4\}$, and it consists of two equal-length pairs at two positions. A **progression** uses two sites at one position $a$ and one at each of $e\ne f$ with $c_e+c_f=2a$. The remaining **generic** four-sets use four distinct positions.

**Initial pair loads.** Write $n_{\rm pos}=10+10h+w$.

- *Record pair.* A four-set containing both sites at a record position $\rho$ is a rectangle or a progression centred at $\rho$. The smaller end of such a progression is below $\rho$, hence a record. The larger end is at most $2c_9$, hence also a record, and records contain no progression. The rectangles come from the $w$ wheels and the $h$ dummies of the same edge, which gives load exactly $w+h=T$.
- *Wheel nonedge pair.* It meets $w-1$ rectangles, since records and dummies carry only edge pairs. By Lemma 1(3), each progression centred at its position adds at most two four-sets. Its load is at most $w-1+2(K-1)=T-1$.
- *Pair at two positions,* $\{(a,x),(b,y)\}$. Count the other two sites $u,v$. If $u+v$ equals the pair's sum, then $u,v$ carry labels $x,y$ at positions with $c_e+c_f=c_a+c_b$. Lemma 1(1) allows at most $2K-1$ such sets when $x\ne y$, and at most $K-1$ when $x=y$. If $u-v$ equals the pair's difference, then $c_e-c_f=c_b-c_a$ and the labels have the same difference. Lemma 1(2) gives at most $K-1$ sets when $x\ne y$. When $x=y$ it gives at most $6K-1$, since any common label works. The load is at most $7K-2$.

Record pairs, dummies and wheel edge pairs are the only pairs that can reach $T$, provided $7K-2<T$.

**The transcript.** Rules 1–3 never apply: the degree is at most five and there are no triples. Records occupy the ten smallest positions, so their sites are the 20 smallest. The induction of DENSITY now applies verbatim. The lexicographically least eligible pair is always the outstanding record pair at the lowest position. Its Yes inserts exactly the $w$ wheel edges and $h$ dummy edges of its length. Every outstanding record keeps its $T$ rectangles, and loads never increase. After ten Yes answers the graph is $w$ isolated wheels and $10h$ isolated dummy edges. No pair reaches $T$. Every edge has the same positive difference as the record pair that produced it, which is its (T5) witness.

**End vertex loads.** Every surviving four-set is edge-free. Fix a rim site $(a,x)$; the hub's load is smaller. It lies in $2(w-1)$ rectangles of rim nonedge lengths. By Lemma 1(3), at most $4(K-1)$ progressions are centred at $a$. By Lemma 1(4), at most $10(K-1)$ progressions have $a$ as an end, five label choices per progression. For a generic four-set, the partner $(b,y)$ of $(a,x)$ in its pairing determines it together with the ordered pair $(e,f)$ at labels $(x,y)$. Lemma 1(1) leaves at most $2K-2$ pairs $(e,f)$ for each $b$, and the case $y=x$ counts each set twice. Dummy sites carry only two labels and obey the same bound. Altogether

$$ \text{vertex load}\le 2(w-1)+14(K-1)+11(K-1)(n_{\rm pos}-1). $$

## [paper proof] Many pools and the exponent

For $k\ge2$ pools, scale the block of pool $j$ by the $j$-th prime $s_j$ above the unscaled width $W_0=63\max c+31$. Place the blocks at $1+RA_j$ with Erdős–Turán indices $A_j$ and $R=2s_{k-1}W_0+1$, as in DENSITY. A four-set across blocks would need two pairs of equal length $s_j\ell=s_{j'}\ell'$ with $j\ne j'$ and $\ell,\ell'\le W_0<s_j,s_{j'}$. This is impossible for distinct primes. So the blocks are independent copies of the one-pool analysis. The lexicographic induction runs block by block, and the target remains Sidon by DENSITY's block-index argument.

Choose $g=\lfloor L/23\rfloor$. Then $K\le2g-1$, $h<2L/11$, $7K-2<T$ and $n_{\rm pos}=T(1+o(1))$. The vertex bound is at most $22gT(1+o(1))<V$ for both tables, since $V\ge LT$. By the prime number theorem $s_{k-1}=O(W_0+k\log k)$. Also $W_0=O(T^2/g)=O(L^3)$, while $k$ grows like $m^{13/24}$ up to logarithms. The largest site is therefore

$$ O\!\left(k^2\,s_{k-1}W_0\right)=O\!\left(k^3\log k\cdot T^2/g\right). $$

The largest $k$ fitting in $[1,M]$ gives $t=k(T-h)=\Theta\bigl((MgT/\log m)^{1/3}\bigr)=\Theta\bigl(m^{2/3}L(\log m)^{-1/3}\bigr)=\Theta\bigl(m^{19/24}(\log m)^{-1/3}\bigr)$ for both tables. This confirms the heuristic exponent of t-fff9d7cdcb up to the logarithm. Here $|U|=k(6w+20h)$, $|F|=20k$ and $r=10k$.

For (T0), $n=k(6w+20h)=O(m^{19/24})\le24m$, and $20kL\le12n$. For (T1), $\Delta=5<L$. For (T2), the edge-free count is at most $\tfrac14\cdot6kw$ times the vertex bound, which is $O(kLT^2)=O(m^{7/6})\le24mL^3$.

## [exact computation] Replays

Every row uses $h=4(g-1)=2(K-1)$ dummies per edge, and its $t$ equals $k(T-h)$. "Width" is the largest site. "DENSITY width" is the largest site of DENSITY's host with $T$ wheels per pool and the same number of pools. Load columns give the exact maximum and, after the slash, the paper bound.

| $L$ | table | $g$ | pools $k$ | $T$ | $V$ | $K$ | $h$ | $t$ | width | DENSITY width | wheel nonedge load | two-position load | end vertex load | paper vertex bound | edge-free / $Q_4$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | ordinary | 2 | 1 | 36 | 216 | 3 | 4 | 32 | 553,109 | 266,774 | 33 / 35 | 12 / 19 | 133 | 1,872 ≥ V | 3,955 / 8.7e9 |
| 8 | ordinary | 2 | 1 | 64 | 512 | 3 | 4 | 60 | 949,253 | 728,942 | 61 / 63 | 12 / 19 | 208 | 2,544 ≥ V | 12,921 / 2.1e11 |
| 12 | ordinary | 3 | 1 | 144 | 1,728 | 5 | 8 | 136 | 2,360,327 | 3,027,686 | 138 / 143 | 18 / 33 | 727 | 10,226 ≥ V | 112,813 / 1.8e13 |
| 16 | ordinary | 4 | 1 | 256 | 4,096 | 7 | 12 | 244 | 4,620,767 | 8,982,950 | 247 / 255 | 25 / 47 | 1,779 | 25,188 ≥ V | 533,818 / 4.2e14 |
| 8 | ordinary | 2 | 2 | 64 | 512 | 3 | 4 | 120 | 9,911,966,930,498 | 89,680,094 | 61 / 63 | 12 / 19 | 208 | 2,544 ≥ V | 25,842 / 2.1e11 |
| 6 | final | 4 | 1 | 576 | 221,184 | 7 | 12 | 564 | 15,703,349 | 43,268,054 | 567 / 575 | 26 / 47 | 4,283 | 46,948 < V | 2,990,541 / 8.7e9 |
| 6 | final | 8 | 1 | 576 | 221,184 | 15 | 28 | 548 | 11,421,554 | 43,268,054 | 554 / 575 | 45 / 103 | 7,517 | 130,188 < V | 5,813,868 / 8.7e9 |
| 7 | final | 4 | 1 | 784 | 351,232 | 7 | 12 | 772 | 26,142,575 | 79,635,686 | 775 / 783 | 26 / 47 | 6,031 | 61,092 < V | 5,681,602 / 4.7e10 |

In every row the end vertex load is below $V$ and every non-designated initial pair load is below $T$. The rows cover $L\in\{6,8,12,16\}$ for the ordinary table and $L\in\{6,7\}$ for the final table.

**What the small rows do and do not show.** For one pool, the one-block host is 2.8 to 3.8 times narrower than DENSITY's in the final rows, and narrower from $L=12$ on in the ordinary rows. At $L=6,8$ ordinary, the records and dummies cost more than the compression saves. The two-pool row is far wider than DENSITY's, because the second block is scaled by a prime above $W_0$. That scaling pays off only once $k\log k\gg W_0$. The exponent claim rests on the [paper proof] above. The replays check the transcript, the certificates and the load bounds exactly at small sizes, and they do not exhibit the asymptotic gain for $k\ge2$.

Runtime: 314 s for all eight rows on one core, with a peak of 5.6 GB. A second run reproduced density2.log byte for byte.

The script builds each host, recomputes every initial pair load from sum and difference counts, and checks that only marks, dummies and wheel edge pairs reach $T$, with marks at exactly $T$. It also checks the paper's two pair bounds: at most $w-1+2(K-1)$ for a wheel nonedge pair and at most $7K-2$ for a pair at two positions. It runs the accepted thresholds-option refiner. It checks the record order, the ten-plus-one steps, the components, the origin and (T5) length of every edge, the exact $12/5$ against $2$ wheel certificate on every copy, and the edge-free four-sets and vertex loads on the live graph. For the two-pool row it also checks that the two blocks share no four-set. The constants of Lemma 1 are recomputed exactly for each position set. [Checker](density2.py) · [Output](density2.log) · [Accepted refiner](reach_fastrefine.py) · [DENSITY host](density.py)

Every row satisfies the paper's pair bound $7K-2<T$. In the ordinary rows the paper's vertex bound exceeds $V$, so there the vertex condition rests on the exact computation alone. The final-table rows also meet the paper's vertex bound.
