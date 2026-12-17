# Packing S1 and five-wheel atoms in the final refinement for Erdős #530

**[paper proof]** Let $m=\sqrt M$ and $L=\lceil m^{1/8}\rceil$. For either threshold table and every sufficiently large $M$, there is a host $C\subseteq[1,M]$ and a Sidon target $I\subseteq C$ whose final refinement returns $t=\Theta(m^{3/4})$ isolated copies of S1 for every order of ties within a rule. The construction works for any fixed connected graph on at least two vertices. Ten recorded pairs per pool suffice for the five-wheel and thirteen for S1, with two helper sites per pair. For the census's lexicographic order, a second construction uses zero helper sites. For either S1 or the five-wheel, at least $t$ live vertices must be deleted to obtain an h-perfect graph.

**[open]** Whether a final host at these parameters can produce $t\ge c m$ disjoint obstructions for a fixed $c>0$ remains open. The construction below falls short by a factor of order $m^{1/4}$. Whether the earlier reductions can supply these hosts is a separate open question. [First-stage reachability for S1](REACH.md)

## [paper proof] The blocks and the Sidon target

Write $W_5$ for a five-cycle with a sixth vertex joined to its whole rim. Use the first five sites of $D=(0,1,3,7,15,31)$ in this cyclic order and the last site as hub. The 15 positive differences in $D$ are distinct. Indeed the sites are $2^i-1$ for $0\le i<6$, and $2^j-2^i=2^i(2^{j-i}-1)$ determines $i$ and then $j$. Ten differences represent edges and five represent rim nonedges.

Fix $L\ge6$. In rule order, the ordinary thresholds are $(L,L,L^2,L^2,L^3)$ and the final thresholds are $(L,2L,8L^2,16L^2,1024L^3)$. Let $T$ be the fourth threshold and $V$ the fifth. In each of $k\ge1$ pools put $T$ wheel blocks and ten record blocks. There are $B=k(T+10)$ blocks. [Threshold definitions](../../../../ErdosSwarm/Erdos530Gap93/Data.lean) · [Lexicographic refiner](reach_fastrefine.py)

Pool $j$, $0\le j<k$, has scale $s_j=31(k-1)+1+j$. A wheel block has offsets $s_jD$. For each of its ten edge differences $d$, measured in the scaled block, make one record block with offsets $\{0,d\}$. All 15 internal lengths of one pool are disjoint from those of every other pool. To see this, the ratio of the largest scale to the smallest is at most $32/31$. Distinct positive integers up to 31 have ratio at least $31/30$ when the larger is divided by the smaller. Equal unscaled lengths can agree after scaling only within one pool.

Order all the record blocks first, followed by all the wheel blocks. Take the least prime $p\ge B$ and, for $0\le i<B$, set

$$
A_i=2p i+(i^2\bmod p),\qquad R=2\cdot31\max_j s_j+1.
$$

The sites of block $i$ are its offsets translated by $1+RA_i$. The $A_i$ increase and form a Sidon set, including diagonal sums. Equality of two sums of $A_i$ gives equality of the sums of the indices, since each pair of residues adds to less than $2p$. Reducing modulo $p$ gives the same sum of squares. As $p$ is odd, the two index pairs also have the same product modulo $p$ and hence the same unordered roots in $\mathbb F_p$. All indices lie in $[0,p)$. This is the Erdős–Turán integer construction. [Terminal notes, Proposition U](NOTES.md)

All sums of two offsets are less than $R$. Thus an additive four-set must have the same multiset of block indices on both sides of its sum equality. Each single block has distinct positive differences. Consequently every additive four-set consists of two sites in each of two different blocks, forming a pair of the same internal length $d$ in each. Conversely each such choice gives one four-set, since $x+(y+d)=(x+d)+y$. For each length a block has at most one pair, so this describes every four-set exactly once.

Take $I$ to consist of both sites in each record block and the hub in each wheel block. For two sums in $I$ to agree, they must have the same block indices. Inside a block with at most two target sites all unordered pair sums, doubles included, are distinct. A nontrivial equality across two blocks would need two target sites at the same positive internal length in each. Only record blocks have two target sites, and their lengths are all distinct. Hence $I$ is Sidon.

## [paper proof] The queries and the terminal graph

A record pair of length $d$ lies in exactly $T$ four-sets, one from each wheel in its pool. Initially the corresponding pair in a wheel also has load $T$, from the record block and the other $T-1$ wheels. An unwanted internal pair has load $T-1$. A pair with endpoints in different blocks has load at most five. Choosing the other site in its first block gives at most five choices, and its internal length determines at most one partner for the second endpoint.

The algorithm queries each record pair, in its block order, with rule 4. Inductively, the graph consists just of the edges of previously queried lengths within the wheels. Its maximum degree is at most five and there are no forbidden triples, so rules 1–3 are ineligible. Each outstanding record pair still has all $T$ active four-sets. Each such four-set contains only a record pair and the wheel pair of its own length, with no cross edge. Cross-block pairs have load below $T$. The earliest outstanding record block therefore gives the lexicographically least eligible pair. Its answer is Yes, removes the two record sites and inserts precisely the $T$ wheel edges of that length. Rule 4 takes priority over rule 5.

After the $10k$ queries the live graph is the disjoint union of $kT$ copies of $W_5$. An edge-free four-set now comes from one of the five rim nonedge lengths in two distinct wheels of the same pool. Each rim vertex lies in exactly $2(T-1)$ such four-sets and the hub lies in none. An internal pair has active load at most $T-1$ and the cross-block bound of five still applies. Since $2(T-1)<V$ for both tables, the process stops. In particular, every edge has its own rule-4 Yes witness in (T5), with exactly the same positive difference.

The resulting counts, with $n=|C|$, are

$$
\begin{aligned}
t&=kT, & |U|&=6kT, & |F|&=20k, & r&=10k, & n&=k(6T+20),\\
Q_{\rm initial}&=k\bigl(15\binom T2+10T\bigr), &&
Q_{\rm edge\text{-}free}=5k\binom T2 .
\end{aligned}
$$

In particular $t/|U|=1/6$ and $|F|/|U|=10/(3T)$. Each record pair obtains all $T$ of its witnesses from the wheels it helps produce.

Each wheel is a clique-cutset atom. As long as the hub remains, it connects the remaining rim sites. A clique containing the hub deletes at most two consecutive rim sites with it and leaves a connected rim path or cycle. For the exact certificate put $x_v=2/5$ on the rim and $x_h=1/5$ at the hub. Each maximal clique has the hub and two consecutive rim vertices, and the only odd hole is the five-cycle, of total weight $2$. Thus $x$ meets all h-perfect relaxation inequalities. With objective weights 1 on the rim and 2 at the hub, $x$ has value $12/5$ while a stable set has weight at most 2. Every deletion to h-perfection must hit each isolated wheel. The accepted five-wheel theorem already proves the maximum-rule inequality on this atom. [Five-wheel inequality and maximum-rule result, §3](../antihole/NOTES.md)

## [paper proof] Forcing the record pairs for every tie order

Lean's choice of a candidate within a rule is unspecified. To force the same wheel components for every such choice, use $w=T-1$ wheel blocks per pool. For each unscaled edge length $d$, use the four offsets

$$ 0,\quad H,\quad H+d,\quad 2H+d,\qquad H=63. $$

Mark the inner two sites. The outer two are helpers with the same sum as the marked pair. Scale all offsets of pool $j$ by $s_j=157(k-1)+1+j$. The largest unscaled offset is now $157$, so use $R=2\cdot157\max_j s_j+1$ and $B=k(w+10)$ in the same Sidon indexing. The scale ratio is at most $158/157<157/156$, which separates all unscaled lengths up to $157$ between pools as before. The target still uses the two marked sites of each record block and one hub per wheel, so the same argument proves it is Sidon. [Lean candidate selection](../../../../ErdosSwarm/Erdos530Gap/Queries.lean)

A marked pair belongs to $w$ four-sets with wheels and one within its own block, giving exactly $T$. In the following count all lengths are in unscaled units of their pool. The other internal lengths of a record block are $H$ twice, $H+d$ twice and $2H+d$ once. They all exceed 31. Only $H$ recurs in a different record block. An individual pair of length $H$ lies in at most $2\cdot9+1=19$ four-sets, including the one internal four-set. Each other unmarked pair in a record block lies in just that internal four-set. In a wheel a desired pair has load $w$ and a nonedge pair has load $w-1$. A cross-block pair has load at most ten, since each of at most five choices of a partner in the first block allows at most two sites at that distance from the second endpoint.

Thus **only the designated record pairs reach $T$**. A Yes inserts $w$ wheel edges of its length and the helper edge in its own block. Its helper edge has the same sum as the marked pair and hence satisfies (T5). Counts of active four-sets can only decrease. Every outstanding mark keeps its own internal four-set and its $w$ supporting wheel four-sets until it is queried. No inserted edge meets any of these four-sets in both endpoints. As before, rules 1–3 are ineligible. The order of the Yes answers therefore has no effect on the resulting graph.

The output consists of $kw$ isolated wheels and $10k$ isolated helper edges. All helpers are adjacent to their sole block partner, so every edge-free four-set again uses two wheels. There are exactly $5k\binom w2$, with maximum vertex load $2(w-1)<V$, and no rule remains eligible. Initially there are $k(15\binom w2+10w+190)$ four-sets. The additional 190 per pool comprise ten internal four-sets and $4\binom{10}2$ rectangles at length $H$ between record blocks. Here $|F|=20k$, $r=10k$ and $|U|=k(6w+20)$. The required number of deletions as a fraction of $|U|$ is at least $w/(6w+20)$, which tends to $1/6$.

## [paper proof] How many pools fit in the interval

Bertrand's postulate gives $B\le p<2B$. Hence $A_i<2pB\le4B^2$, $R\le1985k$, and the largest site is at most $5RB^2$. Since $T+10\le17L^2$, this is at most $3{,}000{,}000\, k^3L^4$. For all sufficiently large $M$, take

$$ k=\left\lfloor\left(\frac{M}{3{,}000{,}000\,L^4}\right)^{1/3}\right\rfloor. $$

Then every site lies in $[1,M]$, $k=\Theta(m^{1/2})$, and $t=kT=\Theta(m^{3/4})$. For the version with helpers use $75{,}000{,}000$ in place of $3{,}000{,}000$. Its radix is at most $49{,}613 k$, its block count is $k(T+9)$, and the same computation gives $t=k(T-1)=\Theta(m^{3/4})$. In both layouts the last block begins at $1+RA_{B-1}$, with $R\ge k$ and $A_{B-1}\ge2B(B-1)\ge B^2$. The distance from the first site to the last is at least $k^3 T^2$. This forces $t=O((MT)^{1/3})=O(m^{3/4})$ at these spacings. Translating all sites by $M-\max C$ places the last site at $M$ and preserves the transcript.

For (T0), $n=O(m^{3/4})\le24m$ for all sufficiently large $M$. The record budget follows from $20kL\le12k(6T+20)\le12n$ for either construction. For (T1), $\Delta=5<L$. For (T2), the exact edge-free count is $O(kT^2)=O(m)$, within the allowance $24mL^3$ for all sufficiently large $M$. The finite replays check these three bounds directly. [Terminal bounds (T0)–(T2)](NOTES.md)

## [paper proof] Packing S1 or any fixed connected graph

Let $G$ be a fixed connected simple graph on $h\ge2$ vertices with $e$ edges, minimum degree $\delta$ and maximum degree $\Delta_G$. Replace the wheel by the sites $2^i-1$, $0\le i<h$, and assign one record pair to each edge of $G$. The distinct-difference proof applies verbatim. Put $D_0=2^{h-1}-1$, $H=2D_0+1$ and $b=2H+D_0$. Use the four-site record blocks above, scales $b(k-1)+1+j$, and radix $2b\max_j s_j+1$. Take all marked sites and any one designated vertex in each copy as the Sidon target.

For $w=T-1$ copies in a pool, each marked pair has load $T$. Each internal pair in a copy has load at most $w$. Unmarked pairs in record blocks have load at most $2(e-1)+1$ and cross-block pairs have load at most $2(\max(h,4)-1)$. Both bounds are below $T$ for all sufficiently large $L$. The maximum eventual degree is $\max(1,\Delta_G)<L$. The induction on outstanding marks therefore applies for every tie order. After all $ke$ Yes answers, each vertex in a copy has active load at most $(h-1-\delta)(w-1)$. This is below $V$ for all sufficiently large $L$ in both tables since $V/T\to\infty$. The helper endpoints have active load zero.

The components are $kw$ copies of $G$ and $ke$ helper edges. The exact edge-free count is $k(\binom h2-e)\binom w2$. With $B=k(w+e)$ the maximum site is $O_G(k^3T^2)$, so one can take $k$ of order $(M/T^2)^{1/3}$ and obtain $\Theta_G(m^{3/4})$ isolated copies. Since $w+e\ge T$, the last-block lower estimate also applies. Here $|U|=k(hw+2e)$, $|F|=2ke$ and $r=ke$. Thus $t/|U|\to1/h$ and $|F|/|U|=\Theta_G(L^{-2})$. The helper-free version uses $w=T$ copies, two-site record blocks and the same lexicographic proof, with zero residual helper edges.

For S1, take the seven-cycle and replace two vertices at cyclic distance two by two adjacent twins each. It has $h=9$ and $e=13$. A clique meets at most two consecutive fibres. Deleting it leaves a connected chain or cycle of nonempty fibres, so S1 is a clique-cutset atom. Each fibre $A$ receives the coordinates $1/(2|A|)$ on its vertices. A maximal clique has total coordinate sum one. An induced cycle of length at least four can use at most one of a pair of true twins, and the only possible odd hole projects onto the seven-cycle. Its coordinate sum is $5/2+2/4=3$. The full point has sum $7/2$ while a stable set uses at most three fibres. [Accepted S1 certificate](REACH.md)

## [paper proof] The fixed-pool bound

For comparison, swarm entry 49928 gives the following bound for genuine terminal graphs with maximum degree $\Delta$ and at most $Q_4$ edge-free additive four-sets. Suppose $r$ specified record pairs witness both edges of each of $b$ vertex-disjoint induced three-vertex paths. These paths have nonadjacent endpoints. A step along an edge from $x$ takes the form $s-x$, $x+d$ or $x-d$ for a sum or difference of a witnessing pair. Composing two steps therefore labels the endpoint pair by one of $K\le9r^2$ fixed sums or signed differences. Use a single label per path, orienting the paths first.

If $n_j$ paths use label $j$, any two of their endpoint pairs form an additive four-set. Disjointness makes these four-sets distinct for different pairs of paths. A four-set that contains an edge must have a cross edge between the two endpoint pairs. Among the $2b$ endpoints there are at most $\Delta b$ such edges. Hence $\sum_j\binom{n_j}{2}\le Q_4+\Delta b$, and Cauchy–Schwarz gives

$$ b^2\le K(2\Delta+1)b+2KQ_4. $$

At $L=\lceil m^{1/8}\rceil$, $\Delta<L$ and $Q_4\le24mL^3$, this yields $b=O(r^2L+r\sqrt{mL^3})=o(m)$ when $r=o(m^{5/16})$. If the pool witnesses every edge, deleting the $3b$ vertices of a maximal disjoint packing leaves a union of cliques. The first three sites of a shortest path between nonadjacent vertices in any remaining component would extend the packing. In the helper-free wheel construction a single pool already witnesses $T$ disjoint wheels, and the layout with $t=\Theta(m^{3/4})$ uses $10k=\Theta(m^{1/2})$ different record pairs. [Prior S1 construction](REACH.md)

## [exact computation] Replays at the chain's levels

Here $M=L^{16}$ in each row. The two final-table rows use the larger rule-4 cutoff $16L^2$. There are zero helper sites in all five cases. The last column counts four-sets in $U$ containing no edge.

| $L$ | Table | Pools | $t$ | $\lvert U\rvert$ | $\lvert F\rvert$ | $r$ | $t/\lvert U\rvert$ | $\lvert F\rvert/\lvert U\rvert$ | Initial four-sets | Edge-free four-sets |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | ordinary | 1 | 36 | 216 | 20 | 10 | 1/6 | 5/54 | 9,810 | 3,150 |
| 6 | final | 1 | 576 | 3,456 | 20 | 10 | 1/6 | 5/864 | 2,489,760 | 828,000 |
| 7 | ordinary | 1 | 49 | 294 | 20 | 10 | 1/6 | 10/147 | 18,130 | 5,880 |
| 7 | final | 1 | 784 | 4,704 | 20 | 10 | 1/6 | 5/1176 | 4,611,880 | 1,534,680 |
| 6 | ordinary | 2 | 72 | 432 | 40 | 20 | 1/6 | 5/54 | 19,620 | 6,300 |

The next four runs use one pool with 20 helper sites, $r=10$ and $|F|=20$ in every row.

| $L$ | Table | $t$ | $\lvert U\rvert$ | $t/\lvert U\rvert$ | $\lvert F\rvert/\lvert U\rvert$ | Initial four-sets | Edge-free four-sets |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 6 | ordinary | 35 | 230 | 7/46 | 2/23 | 9,465 | 2,975 |
| 6 | final | 575 | 3,470 | 115/694 | 2/347 | 2,481,315 | 825,125 |
| 7 | ordinary | 48 | 308 | 12/77 | 5/77 | 17,590 | 5,640 |
| 7 | final | 783 | 4,718 | 783/4718 | 10/2359 | 4,600,315 | 1,530,765 |

For S1, the final-table row uses the original $M=5^{16}$. Both rows have one pool, 26 helper sites, $r=13$ and $|F|=26$. Every copy passes the exact $7/2$ against $3$ certificate.

| $L$ | Table | $t$ | $\lvert U\rvert$ | $t/\lvert U\rvert$ | $\lvert F\rvert/\lvert U\rvert$ | Initial four-sets | Edge-free four-sets |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 6 | ordinary | 35 | 341 | 35/341 | 26/341 | 22,200 | 13,685 |
| 5 | final | 399 | 3,617 | 399/3617 | 26/3617 | 2,863,948 | 1,826,223 |

The checker runs the accepted thresholds-option refiner on the integer host. It checks the ordered record, all live neighbours, the specific (T5) witness on every edge, and an exact rational certificate on every claimed atom. The count from rectangles and internal four-sets agrees with the refiner's independent enumeration by equal sums. For ordinary thresholds it compares the entire return tuple in the tabulated rows with the original refiner and counts the edge-free four-sets directly on $U$. A boundary control with 35 wheels at $L=6$ leaves each helper-free record one witness short and makes zero queries. A two-pool control with helpers counts exactly the 20 designated pairs at cutoff. Reflecting the sites reverses the entire record order and reproduces all 70 isolated wheels and 20 helper edges. [Checker](density.py) · [Output](density.log) · [Accepted refiner](reach_fastrefine.py) · [Exact wheel certificate](../../terminal-census/census.py) · [Exact S1 certificate](reach.py)

The complete run took 281 seconds and used 3.51 GiB of peak resident memory. Run in this directory with the Python standard library.

~~~sh
python3 -IB density.py > /tmp/erdos530-wheel-density.log
cmp density.log /tmp/erdos530-wheel-density.log
~~~

**[paper proof]** Phal–Gemini give a strict upper coefficient below one for the guaranteed Sidon subset size in #530. On the lower side, Bailleul–Riblet proved the coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ found in the available collection, followed by Park's proof. Literature comparison was limited to the offline collection. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October 2026 report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
