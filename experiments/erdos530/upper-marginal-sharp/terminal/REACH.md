# Which stages of the Erdős #530 chain can preserve S1?

**[paper proof]** S1 is the seven-cycle with two vertices at distance two replaced by adjacent twins. Each twin keeps both original neighbours. At the original scale $M=5^{16}$, a Sidon target of size 78,129 admits a first-stage sample for which the remainder contains all nine sites of S1 and its four designated record sites. On the nine sites, the pairs support exactly the 13 S1 edges. A pair $\{a,b\}$ supports $xy$ when $x+y=a+b$ or $|x-y|=|a-b|$. Every pair in that row belongs to at least 78,124 additive four-sets in the first container.

**[exact computation]** On the separately constructed 119- and 1,615-site inputs of swarm entry 49928, the second reduction makes zero queries under either threshold table. The matching last refinements give isolated non-h-perfect S1 components.

**[open]** A complete run from $[M]$ producing such a component remains open. The large pair loads in the genuine first container force the second reduction to act. A 128-site replay below exhibits the loss of five core sites in this step.

## The two refinements on the specified hosts

**[paper proof]** Write $m=\sqrt M$, $h=\lceil m^{7/8}\rceil$, $L_1=\lceil m^{1/4}\rceil$ and $L=\lceil m^{1/8}\rceil$. The first reduction samples $h$ points $T$ of a Sidon target $I$. It queries the least maximum-degree vertex of the difference graph of $T$ until fewer than $4M/h$ vertices remain. Its container $C_1$ is $T$ together with the recorded points and the remainder. The second reduction at $L_1$ gives $C_2=F_1\cup U_1$. The last reduction starts afresh on $C_2$ at $L$. Our query order is the census order. [Chain and tie order](../../terminal-census/NOTES.md) · [First-reduction proof](../../upper-slope/NOTES.md)

**[paper proof]** At level $l$, the cutoffs for vertex-edge, pair-triple, vertex-triple, pair-quadruple and vertex-quadruple counts respectively are

| Table | Rule 1 | Rule 2 | Rule 3 | Rule 4 | Rule 5 |
|---|---:|---:|---:|---:|---:|
| Ordinary | $l$ | $l$ | $l^2$ | $l^2$ | $l^3$ |
| Thresholds.final | $l$ | $2l$ | $8l^2$ | $16l^2$ | $1024l^3$ |

Initially the edge and triple sets are empty and all additive four-sets are active. Thus there is no query if and only if every pair load is strictly below rule 4's cutoff and every vertex load is strictly below rule 5's cutoff. Equality makes the corresponding rule eligible. With no query, $F_1=\varnothing$ and $U_1=C_1$ for every target. [Lean threshold definitions](../../../../ErdosSwarm/Erdos530Gap93/Data.lean)

**[exact computation]** In both input hosts the raw S1 sites in vertex order are $(15,-13,1,5,-5,-7,-9,3,-3)$, with marked pairs $(7,11)$ and $(0,2)$. For a final pair cutoff $c\in\{25,400\}$, each marked pair $(a,b)$ gets $\lceil c/2\rceil$ helper pairs of each type $(x,x+b-a)$ and $(x,a+b-x)$. In this alternating order put $x=128(10p^2+2pi+(i^2\bmod p))$ with $p=1009$ and successive $i$ starting at 1 across both marked pairs. Send every raw site $z$ to $4096p^2-z$ and include $1,M$. The four marked sites form the target for these two refinements. Here $L_1=25$ and $L=5$.

| Host sites | Additive four-sets | Max pair load | Max vertex load | Outer queries, ordinary / final table | Rule 4 Yes loads at the last stage, matching table | Final edges |
|---:|---:|---:|---:|---:|---:|---:|
| 119 | 659 | 36 | 87 | 0 / 0 | 32, 33 | 65 |
| 1,615 | 84,061 | 410 | 1,022 | 0 / 0 | 406, 407 | 813 |

**[paper proof]** The count has an independent check. Let $S_s$ count distinct-site unordered pairs of sum $s$ and $D_d$ count pairs of positive difference $d$. For $a<b$ in the host, put $d=b-a$. The number of four-sets through $\{a,b\}$ is
\[
 S_{a+b}+D_d-2-\mathbf 1_{a-d\in C}-\mathbf 1_{b+d\in C}.
\]
A complementary pair has the same sum or the same difference. The original pair appears in both counts. Among the other pairs only the two indicated neighbours can overlap the original, and a disjoint pair cannot have both its sum and its difference. Summing the pair loads at a vertex counts each incident four-set three times.

**[exact computation]** The last refinement records the two marked pairs in order. Six S1 edges come from the first and seven from the second. The checker compares every core vertex's full neighbour set with the prescribed clique blow-up of a seven-cycle. Its fibres in cyclic order are $(0),(1),(6),(4,5),(8),(2,3),(7)$. Each fibre receives total mass $1/2$, divided equally among its vertices. Every clique uses at most two consecutive fibres. An induced cycle of length at least four uses at most one of a pair of adjacent twins, so every odd hole traverses all seven fibres and has mass 3. The exact clique and odd-hole checks also verify this point. Its sum is $7/2$, while the maximum stable-set size is 3. This separates the stable-set polytope from the clique and odd-hole relaxation. [Exact point checker](../../terminal-census/census.py) · [Replay output](reach.log)

## What survives the first reduction

**[Paper proof] Common surviving rows.** Suppose the sample $T$ lies in one residue class modulo $q$. Write a site as $qj+r$ with $1\le r\le q$. Consider any collection of residue classes that contain no points of the initial target $J$ and have the same number $n\ge h$ of sites. There are at least $h$ common indices $j$ for which *every* site $qj+r$ in those classes survives in the remainder.

At a query let $U$ be the live set and $u=|U|$. The sum multiplicities of $T+U$ have second moment $hu+2e(U)$. Each nonzero signed difference of the Sidon set $T$ has a unique representation, so each oriented edge contributes one off-diagonal collision. Cauchy–Schwarz gives
\[
 \Delta(U)\ \ge\ 2e(U)/u\ \ge\ h^2u/(2M)-h\ \ge\ h
 \qquad (u\ge 4M/h).
\]
Every edge stays inside one residue class. In an empty-target class only single negative deletions are possible. Its sequence of deletions is a prefix of its own least-maximum-degree order. Indeed a query in that class must choose its least vertex attaining the local maximum, and queries elsewhere cannot change its edges. The local graph and the tie order in the coordinate $j$ are identical in all the indicated classes. Once a class has $h$ sites, each degree there is at most $h-1$. The last $h$ indices of the common local order therefore survive in all classes.

**[Paper proof] Marking surviving sites.** If $P'$ is a subset of this remainder and $J\cup P'$ is Sidon, use $J\cup P'$ as target and use the same sample $T$. Every queried vertex has the same membership answer, by induction along the original transcript. Thus both runs have identical first containers and remainders. A uniform sample of size $h$ selects this $T$ with probability $\binom{|J\cup P'|}{h}^{-1}>0$.

**[Paper proof] The compact core at the original scale.** Take $q=25$, $h=5^7$ and $M=25h^2$. There is an integer Sidon set of $h$ indices in $[0,h^2-1]$. Indeed, Singer gives a Sidon set of size $h+1$ modulo $h^2+h+1$, since $h$ is a prime power. A random cyclic interval of length $h^2$ contains on average $(h+1)h^2/(h^2+h+1)>h-1$ of its points. Translate a suitable interval to start at zero and retain $h$ points. Use the corresponding sites $25j+7$ as $T=J$. [Bailleul–Riblet, Singer's lemma](https://arxiv.org/abs/2605.03181)

Each residue class has length $h^2$. Choose a common surviving row for the 24 classes other than 7. The nine offsets and the two marked pairs in that row are
\[
 (25,21,1,5,11,13,17,3,9),\qquad (4,6),\ (12,16).
\]
Relative to the seed residue 7 the four marks have residues $5,9,22,24$. Their two-point sums, doubles included, have residues $2,4,6,8,10,14,18,19,21,23$. Thus seed–seed, seed–mark and mark–mark sums occupy disjoint residue sets. Equality of mixed sums fixes the mark and then the seed site. The four marks themselves are Sidon. Adding these marks to $J$ gives the claimed target and a positive-probability sample. The chosen sample has probability $1/\binom{h+4}{4}$. All $152{,}580{,}000{,}001$ first queries answer No, giving $|C_1|=h+4M/h-1=7{,}890{,}624$.

**[exact computation]** On these nine offsets, adjacency by difference $2$ or $4$, or by sum $10$ or $28$, gives exactly S1. The checker compares all the neighbour sets and verifies the same $7/2>3$ certificate. This is a second labelling of S1. The first-stage assertion for the $152{,}587{,}890{,}625$-site interval follows from the common-row proof.

**[paper proof]** For any two distinct sites in the chosen row, the same offsets in each of the other $h-1$ surviving rows give a disjoint pair of equal positive difference. Each such pair completes a different additive four-set. In particular, *every* pair of the 13 displayed sites has initial load at least $78{,}124$, above both outer pair cutoffs, 625 and 10,000. It follows that the second reduction on this genuine first container makes a query. Its choice and the fate of the marked configuration require further information.

## Translates of an arbitrary fixed gadget

**[paper proof]** Let $B\subset\mathbb Z$ be finite and let its nonempty designated record set $P\subseteq B$ be Sidon. For all sufficiently large $M$ one can choose a Sidon target, a translate of $B$, and a positive-probability first sample such that the entire translate is in the remainder and exactly its marked sites belong to the target. The target can have cardinality $\lceil\kappa\sqrt M\rceil$ for every fixed $0<\kappa<1/\sqrt d$, where $d$ need only separate the residues of the marks as follows.

Choose $t_0,d$ so that the marks $P+t_0$ have distinct nonzero residues $A$ and $(A+A)\cap(A\cup\{0\})=\varnothing$ modulo $d$. For example, with $b=1+\max P-\min P$, use $d=4b$ and translate the marks into $[b,2b-1]$. For the original raw marks $\{0,2,7,11\}$, $d=18$ and $t_0=1$ suffice. Reflection preserves the separation. This includes target density $\kappa=0.1024$ for either of the two fixed helper hosts.

Choose a fixed multiple $q$ of $d$ large enough that $q/2>\max B-\min B+d$ and $1-d|B|/q>\kappa\sqrt d$. In $[M]$, the classes $r=1,\ldots,q$ split into at most two consecutive blocks of equal lengths within each block. A block of at least $q/2$ residues accommodates $K=B+t$ with $t\equiv t_0\bmod d$. Start with $d$ times an interval Sidon set in $[1,\lfloor(M-q)/d\rfloor]$ of size $(1-o(1))\sqrt{M/d}$. The classical interval Sidon lower bound supplies these sets. [Bailleul–Riblet, Introduction](https://arxiv.org/abs/2605.03181)

Translate this set by one of $0,d,\ldots,q-d$ and remove the points in classes $K$. Averaged over those shifts the lost fraction is at most $d|K|/q$. For large $M$ one can retain a Sidon set $J$ of exactly $\lceil\kappa\sqrt M\rceil-|P|$ points. All lie in $d\mathbb Z$. Some single class modulo the fixed $q$ contains $h$ of them, since $h=o(\sqrt M)$. Choose those as $T$. The classes in $K$ have a common surviving row. Add the marked sites of that row to $J$. Modulo $d$ the three types of pair sums lie in $\{0\}$, $A$ and $A+A$, respectively. The same mixed-sum argument proves the enlarged target Sidon. Marking the surviving sites preserves the transcript and proves the assertion.

## Necessary size for a query-free second stage

**[paper proof]** At $M=5^{16}$ the 119- and 1,615-site hosts cannot themselves equal a first container because $T\subseteq C_1$ and $|T|=78{,}125$. There is also an upper bound for a genuine $C_1$ to pass through without a query. For any $n$-site host in $[M]$, distribute its $p=\binom n2$ distinct-site pairs over the $s=2M-3$ possible sums. If $p=st+r$ with $0\le r<s$, convexity gives at least $Q_0=s\binom t2+rt$ additive four-sets. Two different pairs of the same sum share no endpoint. Some vertex therefore has load at least $\lceil4Q_0/n\rceil$. The conclusion persists in every superhost. For the compact-core construction, $n=7{,}890{,}624$ gives $Q_0=1{,}572{,}270{,}521{,}265{,}861$. An explicit list of its initial four-sets already exceeds the resources of the offline replay.

**[exact computation]** At $n=3\sqrt M$ this lower bound is 1,562,497, above the ordinary outer vertex cutoff 15,625. At $n=6\sqrt M$ it is 18,749,985, above the larger cutoff 16,000,000. A first reduction ending with a No leaves $\lceil4M/h\rceil-1=20\sqrt M-1$ live sites. Consequently, at this $M$, an initially query-free second stage requires a last Yes that brings the entire first container below the corresponding size bound.

**[paper proof]** As $M\to\infty$, an initially query-free host satisfies $n\le\sqrt M+O(M^{7/16})$ under either table. First $n=O(\sqrt M)$ by applying the preceding sum count to a subset of size $\lceil3\sqrt M\rceil$. Its maximum vertex load is $\Omega(\sqrt M)$, whereas both vertex cutoffs are $O(M^{3/8})$. Now the total four-set count satisfies $Q=O(nM^{3/8})=O(M^{7/8})$. Two pairs with the same positive difference give either a three-term progression or a four-set. Each four-set occurs in exactly two difference pairings. Thus
\[
 \sum_d\binom{D_d}{2}=2Q+\sum_{a\in C}S_{2a}.
\]
The last sum is $O(M^{3/4})$ by Cauchy–Schwarz and $\sum_s S_s^2=\binom n2+2Q=O(M)$. Hence $V=\sum_d(D_d-1)_+=O(M^{7/8})$.

Put $k=\lceil M^{15/16}\rceil$ and count the $n k$ pairs in $C+\{1,\ldots,k\}$ with multiplicity. Their second moment is $nk+2\sum_{d<k}(k-d)D_d\le nk+k(k-1)+2kV$. Cauchy–Schwarz on at most $M+k$ sums yields $n^2\le(M+k)(1+(n+2V)/k)=M(1+O(M^{-1/16}))$, as claimed. Consequently, for all sufficiently large $M$, a first container satisfying the zero-query criterion requires a last Yes of degree at least $4M/h-\sqrt M-O(M^{7/16})$. The estimate uses the interval sliding-window argument with an explicit allowance for repeated differences. See Shubham Phal and Gemini, *An Upper Bound Below* $\sqrt N$ *for Guaranteed Sidon Subsets of N-Element Sets*, “Sliding-window identities and Erdős–Turán bound”.

## Replays and the remaining question

**[exact computation]** At $M=128$, the target $(3,18,30,43,46,65,98,102,107,109)$ and seed 3 give $T=I\setminus\{18\}$. Under $x\mapsto109-x$ all nine original core sites survive 63 negative queries, and the four designated record sites belong to $T$. The ordinary second stage at $L_1=2$ keeps four of the nine in $C_2$. The log records both last-stage replays. At $M=10{,}440$, an independent test using a 59-point Bose–Chowla set and the prescribed $h=58$ leaves 244 common rows in two empty-target classes. It checks the 58 forced indices directly by peeling one isolated class. Adding site 13 as a mark reproduces the same first-stage output. The pair $\{13,14\}$ has load 391, above both outer cutoffs at $L_1=4$. The ordinary second stage processes 5,411,024 four-sets in 2,174 queries. Its 110-site output contains the mark 13 and drops 14. The two last-stage replays on that output give two edges under ordinary cutoffs and zero under the larger cutoffs.

**[paper proof]** Call an additive four-set mixed if it meets both the designated configuration and the rest of the genuine $C_1$. If no mixed four-set exists initially, each refinement acts separately on the two vertex sets. All newly inserted edges and triples arise inside existing constraints, so steps on one side leave the other's local query order intact. The same separation then holds on the smaller $C_2$.

**[open]** The common rows in the construction supply many mixed four-sets. Their effect on the survival and subsequent edge origins of an S1, wheel or antihole is unresolved, as is the density of such terminal components. [Earlier reachability question, §7](NOTES.md) · [Two-length obstruction](TWO_LENGTHS.md)

**[paper proof]** For context on the lower-bound side of #530, the earliest proof of the coefficient $2/(3\sqrt3)$ located in the offline collection is the October 2026 *sidon-palomar* report. Park subsequently gave a proof for real sets. [October report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)

**[exact computation]** From this directory run the following commands. The timed run took 77 seconds and used 1.23 GiB of peak resident memory. The output contains integer counts and exact fractions. The 36 ordinary-table comparisons use the accepted incremental refiner and check its entire return tuple, including the ordered record. [Thresholds-option copy](reach_fastrefine.py) · [Checker](reach.py) · [Expected output](reach.log)

~~~sh
python3 -IB reach.py > /tmp/erdos530-reach.log
cmp reach.log /tmp/erdos530-reach.log
~~~
