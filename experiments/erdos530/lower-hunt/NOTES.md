# Hunting for small Sidon subsets at intermediate energy

The smallest exact value of $s(A)/\sqrt{|A|}$ in this search was **$6/\sqrt{16}=1.5$**. It occurs on $A=\{0,1,\ldots,12,15,20,25\}$, where $\{0,2,9,12,20,25\}$ is optimal. Three complete censuses cover 9,424 possible hosts. We also give individual optimality certificates for 27 instances from seven constructions. Every one of the 27 admits a restriction passing the prime-field class-count threshold $d_p(B)>|A|/2$ at the tested prime. The finite experiments produced no near-extremizer for $c_0=2/(3\sqrt3)\approx0.3849$. Earlier work on dense interval deletions found a smaller finite ratio, $12/\sqrt{107}$. [Earlier finite survey](../small-sets/NOTES.md)

The closest structural example is a sparse rectangle whose row spacing is divisible by a prescribed list of moduli. A typical draw has middle energy and almost all pairs at popular gaps. The full-input prime-field class density tends to zero, and every two-representative scalar cyclic lift at the prescribed moduli has size $o(\sqrt N)$. Reindexing the same points gives a typical Sidon coefficient at least $1-e^{-1}$. At $N=65,536$ the scalar cyclic search found 26 marks, every two-representative lift of that kind has size at most 90, and a coordinate projection produced **229 marks**. The size 229 is a witnessed lower bound. The optimum at this size is open.

Here $s(A)$ is the largest cardinality of a Sidon subset of $A\subset\mathbb Z$, with doubled summands included. Write $r_d=\#\{(x,y)\in A^2:y-x=d\}$ for $d>0$, $R=\binom N2$, and $E=N^2+2\sum_{d>0}r_d^2$ for the ordered additive energy. A light-pair count at $K$ is $\sum_{r_d\le K\sqrt N}r_d$. We use the middle-range and positive-density restriction criteria from the accepted analysis. [Middle energy, §§4–6](../lower-middle-energy/NOTES.md)

## The hosts

Put $V_0=\lfloor N^{5/4}\rfloor$. A planted sample contains a specified set $G$, then chooses $N-|G|$ further sites uniformly without replacement from the remaining host. The deterministic experimental draws use Python's Random with the displayed seed. Statements about typical draws below concern the uniform probability law.

| Name | Construction |
|---|---|
| Rigid interval | In $[0,h^2]$, $h=\lfloor N^{5/8}\rfloor$, plant $G=[0,h]\cup h[0,h]$. Intervals of integers include both endpoints. |
| Box | Sample the proper progression $\{j+2K y:0\le j<K,\ 0\le y<L\}$, with $K=\max(3,\lceil\sqrt N/2\rceil)$ and $L=\lceil V_0/K\rceil$. Its aspect ratio has order $N^{1/4}$. |
| Axes | Use the same progression and plant the entire two coordinate axes. |
| Resonant rectangle | Use $\{j+Ty:0\le j<w,\ 0\le y<r\}$ with the spacing and sparse plant defined below. |
| Bohr | Take the least odd prime $P\ge V_0$, and one seeded frequency $f$. Use every least nonnegative representative satisfying $\max(\|x\|_P,\|fx\|_P)\le b$, where the norm is distance to zero modulo $P$. The least integer $b$ giving at least the target size retains all boundary ties. |
| Dilates | For a prime $q$, take $\lfloor q^{3/5}\rfloor$ independently seeded affine images of the Ruzsa Sidon template modulo $q(q-1)$. Each multiplier is a unit. Take the union of their least nonnegative representatives. |
| Sidon plus progression | Take $2L X+[0,L-1]$. Here $X$ consists of the first $k$ sorted marks of the Ruzsa template at the least odd prime $q\ge k+1$. Both short and long progressions are included. |

All search parameters, including actual Bohr radii, dilations and shifts, are in the machine-readable rows. Small-set witnesses and large-set witnesses are zero-based indices in the sorted integer host. [Host generator](hosts.py) · [Results and witnesses](results.jsonl)

## A rectangle that defeats prescribed scalar cyclic lifts

For $N$ sufficiently large, take
$$
 w=\max\{2,\min(\lfloor N/64\rfloor,\lfloor N^{7/8}/16\rfloor)\},
 \qquad r=\lceil V_0/w\rceil .
$$
The linear cap makes the obstruction visible in the finite tests. Given any finite list of cyclic moduli, choose their common multiple $T\ge2w$. In the experiment $T$ is the least common multiple of $q(q-1)$ for **every** odd prime $q$ up to the largest prime in the lift search. One could take a multiple of all integers up to $N^2$ to include every modulus of order $N$ eventually. The physical diameter is unrestricted.

Use coordinates $(j,y)$ for $j+Ty$. Put $u=\lfloor\sqrt{w-1}\rfloor$ and $v=\lfloor\sqrt{r-1}\rfloor$. Plant the small rectangle $[0,u]\times[0,v]$ and all points $(ui,vk)$ of the full rectangle. Their union $G$ has $O(\sqrt{wr})=O(N^{5/8})$ sites. It contains the integers 0 and 1.

**Proposition 1 (paper proof).** Fix any subset of the rectangle, any $m\mid T$, any affine map of the ambient integers $z\mapsto az+b\bmod m$, and any strict Sidon template in $\mathbb Z/m$. Write
$$
 H(w)=\left\lfloor\frac{1+\sqrt{8w-7}}2\right\rfloor .
$$
At most $H(w)$ distinct image labels lie in the template. Any lift using at most two representatives per label therefore has size at most $2H(w)=o(\sqrt N)$. If $m/\gcd(a,m)\ge w$, **any Sidon lift**, allowing arbitrarily many representatives per label, has size at most $H(w)+r-1=o(\sqrt N)$.

Indeed, an image label depends only on $j$. Choose one offset per distinct hit label. Equal pair sums of chosen offsets induce equal pair sums in the template, which determine the unordered label pair. Each label has one chosen offset, so the offsets are an integer Sidon set. Its positive differences are distinct among $1,\ldots,w-1$, giving $\binom h2\le w-1$ for $h$ hit labels. This proves the first two assertions, including nonunit multipliers and translated templates.

Under the period condition, offsets are injective modulo the map, so every fibre has a single offset. If a Sidon selection takes $k_i$ points from occupied fibre $i$, all its within-fibre positive differences across all fibres are distinct among $T,2T,\ldots,(r-1)T$. Thus $\sum_i(k_i-1)\le\sum_i\binom{k_i}{2}\le r-1$. The asymptotic estimates use $w\asymp N^{7/8}$ and $r\asymp N^{3/8}$. The assertion holds for every restriction of the host as long as the map used is the indicated ambient scalar map. Other Freiman maps are available on this very rectangle.

**Proposition 2 (paper proof).** On every planted resonant sample, the full-input class count is exactly
$$
 d_p(A)=|\{(j\bmod p,y\bmod p):(j,y)\in A\}|\le p\,r .
$$
In particular $d_p(A)=o(N)$ at every $p\asymp\sqrt N$. On the axes sample the same equality holds, with upper bound $Kp$. At $p\sim\sqrt{3N/4}$ this is at most $(\sqrt3/4+o(1))N$. On the rigid interval sample $d_p(A)=|A\bmod p|\le p$.

Whenever $d_p(A)<N$, the full input also fails the short-box test in every dimension. An injective sum-preserving integer chart with every coordinate diameter below $p$ would distinguish all $N$ symbols after reduction modulo $p$. [Accepted integer box criterion](../lower-middle-energy/NOTES.md#4-a-test-for-general-inputs-over-a-prime-field)

To see this, let $F$ preserve all equal pair sums with values in any abelian group and subtract $F(0)$. On the planted small rectangle the consecutive equalities on the two axes force constant increments. The identity $(j,y)+(0,0)=(j,0)+(0,y)$ then gives $F(j,y)=j\alpha+y\beta$. On the coarse grid the steps have the known values $u\alpha,v\beta$ from the small rectangle. Axis increments and the same rectangle equality determine $F$ there as well. Every remaining point is a coarse grid point plus a small remainder point by Euclidean division in each coordinate. Its sum with zero determines its value. Conversely the coordinate map preserves equal sums since $T>2(w-1)$. Applying this argument to the universal $\mathbb F_p$ symbol map gives the equality. On the axes sample the entire axes are already present. On the interval, $F$ is affine first on $[0,h]$, then on multiples of $h$, and each $x$ is $h\lfloor x/h\rfloor+(x\bmod h)$. This last scaffold is the accepted rigid integer construction. [Symbol-space test and rigid interval, §§4, 6](../lower-middle-energy/NOTES.md)

## Middle energy, popular gaps and row density

**Proposition 3 (paper proof).** For the rigid interval, box, axes and resonant families, with probability tending to one,
$$
 E(A)=\Theta(N^{11/4}).
$$
Deterministically, the fraction of pairs at gaps of multiplicity at most $K_0\sqrt N$ is $O(K_0 N^{-1/4})$ for each fixed $K_0$. With probability tending to one, no subset of positive relative size can have positive density in a union of long progressions in the given coordinates. More precisely, if $B\subseteq A$ is covered by $k$ arithmetic progressions of $L$ terms and nonzero real steps, then simultaneously for every such cover
$$
 |B|\le |G|+11k\lceil L/\lceil N^{1/100}\rceil\rceil .
$$
Here $G$ is empty for the unplanted box. The row assertion applies even if different progressions have different steps.

**Proof.** Write $V$ for the full host size, of order $N^{5/4}$. There are $O(V)$ possible ordered differences in the interval or the rectangle, using the pair of coordinate differences in the latter. Cauchy–Schwarz gives $E(A)\ge N^4/|A-A|$. The light-pair numerator is at most $K_0\sqrt N\,|A-A|$, proving the deterministic claims.

First sample $N$ sites without a plant. The expected energy is
$$
 O\big(V^3(N/V)^4+V^2(N/V)^3+N^2\big)=O(N^{11/4}).
$$
Three entries determine a fourth, and a solution with exactly three distinct sites is a three-term progression, determined by two. Diagonal solutions cost $O(N^2)$. A fixed set of $t$ distinct sites is sampled with probability at most $(N/V)^t$. Expose a uniform permutation and form the planted sample by taking $G$ and its first $N-|G|$ nonplant sites. This changes at most $|G|$ of the first $N$ sites. A swap changes at most $8N^2$ ordered energy terms, by fixing the swapped entry and any two other entries. Since $|G|=O(N^{3/4})$ in all four families, the same upper order holds for the planted expectation. For concentration, expose successive sampled nonplant sites. Two choices for the next site have completions coupled by transposing those sites, which changes the completed set by at most one swap. The conditional-mean martingale has increments bounded by $8N^2$, hence variance at most $64N^5$ by orthogonality. Chebyshev bounds deviations of $N^{11/4}$ by $O(N^{-1/2})$.

Put $t=\lceil N^{1/100}\rceil$. At most $V^2t^2$ progressions of $t$ terms contain two host sites, because two sites and their index positions specify the progression. The probability that some such progression contains twelve sampled **nonplant** sites is at most
$$
 V^2 t^2\binom{t}{12}\big(N/(V-|G|)\big)^{12}=O(N^{-0.36}).
$$
Split an arbitrary progression into blocks of at most $t$ consecutive terms and extend the last block to $t$ terms. On the complementary event each block contributes at most eleven nonplant sites. Add the plant once across the union. If $|B|/(kL)$ is bounded below, then $kL=O(N)$ and the displayed bound is $o(N)$ as $L\to\infty$. This argument also applies to the compact coordinate embeddings used here. Row density after choosing new sum-preserving coordinates on an arbitrary restriction remains open.

Consequently the accepted low-energy, high-energy, and bounded-doubling tests all fail on every fixed-positive-fraction restriction of a typical sample. This follows from the accepted Proposition 6 with $|A-A|=O(N^{5/4})$ and $E(A)=o(N^3)$. Its combined light-pair estimate has limiting coefficient $c_0$ on these hosts. [Middle energy, §6](../lower-middle-energy/NOTES.md) · [Distinct-difference lift](../lower-low-energy/differences.md)

## A lift that succeeds on typical draws

**Proposition 4 (paper proof).** For each of the four sampled families in Proposition 3 and every $\epsilon>0$,
$$
 \Pr\{s(A)\ge(1-e^{-1}-\epsilon)\sqrt N\}\longrightarrow1 .
$$
For the resonant rectangle this coexists with the deterministic obstruction in Proposition 1.

**Proof.** Use the identity map on the interval. For a rectangle of width $w$ send $(j,y)$ to $j+wy$ (use $w=K$ in the box). This maps the full host bijectively onto $[0,V-1]$ and preserves every equal pair sum in the input because both coordinates do. Let $q$ be prime with $q\sim\sqrt N$, as supplied by the same prime-number input used for Ruzsa templates, and set $m=q(q-1)$. An unplanted uniform $N$-sample occupies $U$ distinct residues modulo $m$. If residue $i$ contains $v_i$ ambient sites, its probability of being missed is
$$
 \frac{\binom{V-v_i}{N}}{\binom VN}
 =\prod_{j=0}^{N-1}\left(1-\frac{v_i}{V-j}\right).
$$
Uniformly in $i$, $v_i=V/m+O(1)$, $V/m\to\infty$ and $N=o(V)$. The sum of the fractions in this product tends to 1 and the sum of their squares tends to zero. Thus $\mathbb E U/m\to1-e^{-1}$. A swap changes $U$ by at most one, so the same exposure argument gives $\operatorname{Var} U\le N$. Planting changes $U$ by at most $|G|=o(N)$ in the permutation coupling. A uniform translate of the $(q-1)$-point Ruzsa Sidon set hits $U/q$ residues on average. Taking one preimage per hit gives a Sidon subset because the map preserves sums. This proves the result. The finite checker verifies the hypergeometric mean by enumeration. The accepted general random-host half-window estimate is another gain available on the unplanted body. [Park, cyclic extraction and prime choice](https://doi.org/10.5281/zenodo.24528338) · [Random-host occupancy](../lower-low-energy-random/NOTES.md)

## Why the other families leave the search

**Rank-two Bohr sets have bounded doubling.** Let $B\subset\mathbb Z/P$ be the full two-frequency window of radius $b$. A sum in $B+B$ has representatives of its two frequency coordinates in $[-2b,2b]^2$. Choose one representative pair per sum. Partition each coordinate into at most four intervals of integer diameter at most $b$. Subtracting a fixed group element in each nonempty cell injects the elements of that cell into $B$, because both coordinate differences have size at most $b$. Thus $|B+B|\le16|B|$. Integer representatives $A\subset[0,P-1]$ have at most two different integer sums above each cyclic sum. It follows that $|A+A|\le32N$ and $E(A)\ge N^3/32$. This family enters the accepted high-energy regime. [Small doubling and large energy](../lower-small-doubling/NOTES.md)

**Random unions of dilates can meet the middle hypotheses and still contain a much larger Sidon set.** Put $m=q(q-1)$, $k=q-1$, $t=\lfloor q^{3/5}\rfloor$ and let $S_i$ be the $i$th dilated template before its independent uniform translation. Deterministically $N\le tk\le q^{8/5}$ and each translated copy gives $s(A)\ge q-1\ge N^{5/8}-1$.

In fact $N/(tk)\to1$ in probability. The expected loss to overlaps is at most $\binom t2 k^2/m=o(tk)$. Hence $m\asymp N^{5/4}$ with probability tending to one, and $|A-A|\le2m$ gives the same popular-gap conclusion and energy lower order $N^{11/4}$ as above. For the matching upper order, let $F$ be the sum of the translated indicator functions on $\mathbb Z/m$. Its weighted cyclic energy majorizes $E(A)$. Character orthogonality writes this energy as $m^{-1}\sum_\chi|\widehat F(\chi)|^4$, with trivial-character contribution $(tk)^4/m$. For each nontrivial character, conditional on the dilations, the $t$ summands in $\widehat F(\chi)$ are independent, have mean zero and have fixed moduli $c_i=|\widehat{1_{S_i}}(\chi)|$. In the fourth power a surviving index pattern has every index repeated. Its expectation in absolute value is bounded in total by the three pairings, at most $3(\sum c_i^2)^2\le3t\sum c_i^4$. Sum over characters and use the cyclic Sidon energy $2k^2-k$ of each copy. The expected nontrivial contribution is at most $3t^2(2k^2-k)=o((tk)^4/m)$. Markov gives $E(A)=O((tk)^4/m)=O(N^{11/4})$ with probability tending to one. Thus passing the energy and heavy-gap screens on this family is compatible with a planted witness of order $N^{5/8}$.

**Sidon labels plus a progression.** The stride $2L$ separates the offset sums, giving
$$
 N=kL,\qquad E=(2k^2-k)(2L^3+L)/3,\qquad d_p(A)=k\min(L,p).
$$
The energy factors because equal sums are precisely simultaneous equalities in both coordinates. For the class count the slots within a row have constant increment, and the rectangle equalities identify all row increments. The Sidon row labels allow arbitrary independent row origins. Assigning each origin its own basis vector and using a separate offset coordinate realizes the given class count. When $L\asymp\sqrt k$ the low-energy test applies and a row-origin selection already gives $k$ marks. When $L=k^2$, energy has order $N^{8/3}$ and only $O(k^2L)=o(N^{3/2})$ differences are possible. The full-row theorem applies. Reindexing a row label to its index $i$ and then sending $(i,j)$ to $iL+j$ also preserves all equal sums, giving the usual interval pullback. [Full-row bound](../lower-middle-energy2/full-rows/NOTES.md) · [Sidon rows and interval pullback](../lower-middle-energy/NOTES.md)

## Exact searches and their certificates

Each entry gives the host size $N$ followed by its exact maximum $s(A)$. In the grid families the two 24-point draws are seeds 530 and 531 in that order. The other draws use seed 530. “Minimum” denotes a representative minimizing the complete census in the next table.

| Family | Individually certified instances |
|---|---|
| Rigid interval | 16 → 7, 24 → 9, 24 → 9, 32 → 10, minimum 16 → 6 |
| Axes | 16 → 8, 24 → 9, 24 → 9, 32 → 11, minimum 16 → 7 |
| Box | 16 → 8, 24 → 10, 24 → 10, 32 → 11 |
| Resonant rectangle | 24 → 10, 32 → 11, minimum 20 → 8 |
| Bohr, target 16, 24, 32 | 17 → 7, 25 → 9, 33 → 10 |
| Dilates, $q=7,11,13$ | 17 → 8, 38 → 12, 43 → 13 |
| Sidon plus progression, $(k,L)=(6,3),(8,3),(3,9),(4,8)$ | 18 → 8, 24 → 10, 27 → 8, 32 → 9 |

| Complete census | Mandatory sites | Optional sites chosen | Exact sizes and numbers of hosts |
|---|---:|---:|---|
| Rigid, $N=16$ | 10 | 6 of 16 | 5,132 at size 6 and 2,876 at size 7 |
| Axes, $N=16$ | 13 | 3 of 20 | 416 at size 7 and 724 at size 8 |
| Resonant, $N=20$ | 18 | 2 of 24 | 11 at size 8 and 265 at size 9 |

The census enumerates increasing Sidon subsets of the common ambient host, recording their best size and a witness at each **exact** optional support. Adding a new largest mark $a$ contributes the sums $a+S$ and $2a$; they are mutually distinct. An extension is legal exactly when those sums miss the sums already used. For each completion, maximize over all submasks of its optional support, then check the winning witness against the actual integer host. The three minimum masks, indexing the sorted optional sites from bit zero, are 63, 7 and 48. A witness for any completion can be printed with the mask option. [Shared census and witness recovery](census.py)

We used **CaDiCaL 2.1.2 SAT** to prove optimality independently for all 27 named hosts. The accepted integer suffix solver provides an optimal-subset candidate. For a candidate of size $s$, generate the CNF asking for at least $s+1$ selected points. For each nontrivial equal sum put one negative clause on its support. These include the three-point conflicts $a+c=2b$. The auxiliary assertion $z_{ij}$ means that at least $j$ of the first $i$ points are selected. The base units are $z_{i0}$ and $\neg z_{0j}$ for $j>0$. The two recursive clauses express
$$
 z_{ij}\ \Longrightarrow\ z_{i-1,j}\ \lor\ (x_i\land z_{i-1,j-1}).
$$
Requiring $z_{N,s+1}$ is sound by induction. A real selection of sufficient size satisfies the clauses using its true prefix counts. CaDiCaL derived the empty clause on all 27 inputs. The separate Python reader checks each positive LRAT hint by unit propagation under the negation of the proposed clause. There are 532,884 checked additions for the 43-point dilate instance alone. Every lower witness is checked using all unordered integer pair sums, including repeated summands. [SAT encoding, generation and proof replay](certify.py) · [Accepted integer solver](../other_side/sidon_max.c)

All 27 also have **portable upper-proof trees**, stored together with their optimal witnesses. These verify using Python alone. Reading from the last suffix to the first, a bound may increase by one for free. At a plateau $b_i=b_{i+1}$ it suffices to rule out a set of size $b_i+1$ containing site $i$. A node records a valid increasing prefix. Candidates are all later sites individually compatible with that prefix. If $t$ candidates precede site $j$, at most $t+b_j$ further points can be taken. Otherwise the certificate either branches by the next chosen site or supplies a partition of the candidates into groups of pairwise incompatible points. At most one point per group can extend the prefix. The verifier checks all group pairs and all required children. For candidate values $x<y$, the new positive differences are their two lists of gaps back to the prefix and $y-x$. A pair is incompatible exactly when these repeat a difference. For a resonant host the verifier checks equality of the full conflict hypergraphs before using a smaller stride in these calculations. [Tree checker](trees.py) · [Proof files](certificates/)

For the prime-field test, $d_p(B)$ is the number of different point symbols modulo the span of the true pair-sum relations over $\mathbb F_p$. We compute it by row reduction, using $p$ the first odd prime at or above $\sqrt{3N/4}$. One relation to the first pair of each sum spans all pair comparisons for that sum. The signatures of the point symbols in free coordinates therefore give the exact count. The largest possible $d_p(B)$ equals the largest size of a restriction with all symbols distinct. Indeed, select one representative of each different symbol and restrict the symbol map. The images stay distinct. This justifies exhausting restrictions in decreasing size on the eight named hosts with $N\le18$. On larger named small hosts we greedily grow one optimal Sidon witness and eleven independently ordered empty seeds. Each stored restriction has its class count verified. For example, on the 32-point resonant host $d_5(A)=10$, but a checked 21-point restriction has 21 distinct symbols. The smallest passing fraction found among the 27 is $22/43$ on the 43-point dilate host. The maximization over restrictions remains open for the larger asymptotic families. [Symbol counts](diagnostics.py) · [Restriction witnesses](results.jsonl)

## Larger lift searches

The entries are actual sizes of Sidon subsets found. Across all 24 larger hosts, the smallest normalized witness is $229/256$ at $N=65,536$. Thus each of these specific hosts satisfies $s(A)/\sqrt N\ge229/256$. A dash means that the construction supplied no coordinate chart for that test. Column “cyclic” uses ordinary integer residues. Column “chart” first projects two known sum-preserving coordinates into the cyclic group. “Plane” uses a parabola over a prime field. “Window” uses the half-window compression. An available planted Sidon subset competes on the same footing for the last column.

| Host | $N$ | Cyclic | Chart | Plane | Window | Largest found |
|---|---:|---:|---:|---:|---:|---:|
| Rigid | 4,096 | 64 | — | — | 47 | 64 |
| Axes | 4,096 | 69 | 69 | 52 | 48 | 69 |
| Box | 4,096 | 68 | 67 | 55 | 49 | 68 |
| Bohr | 4,097 | 61 | 66 | 57 | 45 | 66 |
| Dilates, $q=149$ | 2,789 | 53 | — | — | 40 | 148 |
| Sidon plus short progression, $128\times12$ | 1,536 | 50 | 47 | 40 | 36 | 128 |
| Sidon plus long progression, $16\times256$ | 4,096 | 67 | 70 | 28 | 48 | 70 |
| Resonant | 272 | 4 | 20 | 16 | 15 | 20 |
| Resonant | 930 | 6 | 36 | 30 | 25 | 36 |
| Resonant | 3,660 | 10 | 65 | 58 | 47 | 65 |
| Resonant | 65,536 | 26 | 229 | 219 | 171 | 229 |

The resonant widths are respectively 4, 14, 57 and 1,024. Proposition 1 bounds any two-representative scalar lift at the prescribed moduli by 6, 10, 22 and 90, each below $c_0\sqrt N$. At 65,536 points there were 56,210,265 light pairs at $K_0=1$ among 2,147,450,880 pairs. The full class count at $p=223$ is 36,644, which already exceeds $N/2$ **at this finite size**. Proposition 2 gives a vanishing fraction asymptotically because $r=o(\sqrt N)$. The 229-point witness uses $j+1024y$ modulo $223\cdot222$ and template shift 34,596. At $N=4,096$ the rigid sample has 129,470 light pairs among 8,386,560 and $d_{59}=59$. The axes sample has 637,718 light pairs and $d_{59}=1,604$. Thus few full-input classes and a small light-pair count can occur even when a cyclic lift finds at least $\sqrt N$ marks.

For completeness, in increasing size the best lifts on the remaining draws were 18 and 35 for rigid ($N=256,1024$), 20 and 37 for axes, 20 and 39 for box, 17 and 34 for Bohr ($N=257,1025$), 30 and 66 for dilates ($N=186,737$), 32 and 64 for short progressions ($N=192,512$), and 25 for the long progression at $N=512$. The data contain the exact energy, sumset size, gap count and three pair-weighted light counts for **every** instance, along with the best lift parameters and the actual subset. In unplanted large boxes, Bohr sets and dilate unions, the field named “chart” in the data is a certified lower bound on $d_p(A)$ from the displayed coordinates. Exact full symbol counts have their own field. The exact energy uses two independent integer convolutions, on sums and differences, whose energy totals must agree. [Finite search and comparisons](check.py) · [Raw measurements](results.jsonl)

The prime grid takes the least odd prime $q\ge\sqrt{cN}$ for $c\in\{3/4,1,3/2,2\}$, omitting duplicates. For cyclic lifts the template is the accepted Ruzsa set modulo $q(q-1)$. Every translate is scored by one point per hit fibre plus a bonus for each different first-pair gap. For the top three translates a maximum matching assigns distinct gaps to fibres using the first twelve sorted members of each. It chooses two endpoints in matched fibres and one point in each remaining occupied fibre. Equal input sums must give the same pair of template labels. A nontrivial equality with different labels would repeat an internal gap, which proves this rule gives a Sidon set. The program also checks the actual output via integer pair sums. [Distinct-gap extraction](../lower-low-energy/differences.md) · [Search implementation](lifts.py)

The coordinate scans use four scalar projections and six invertible plane matrices as listed in the implementation. Every vertical parabola shift is tested for each matrix. Centered Bohr coordinates are used only when $4b<P$, so equality modulo $P$ implies equality of their integer coordinate sums. The window scan uses six reproducible affine parameters for each $q$, a prime $P'$ exceeding the model diameter and $8q(q-1)$, and the initial segment of length $m\lfloor P'/(2m)\rfloor$, $m=q(q-1)$. Equal sums of retained representatives cannot wrap modulo $P'$. On the resonant host we use its Freiman-isomorphic model with stride $2w$ before the window scan. These finite searches give maxima over the stated catalogue and lower bounds on $s(A)$.

## Reproduction and scope

From the repository root, these commands run the repository audit and replay a sample, the censuses and the finite formula checks. The experiment was run with Python 3.12.3.

~~~sh
scripts/check.sh
cd experiments/erdos530/lower-hunt
python3 -B trees.py verify --only resonant-32-530
python3 -B certify.py verify --only rigid-16-min
python3 -B check.py --only resonant-3660-530
python3 -B census.py
python3 -B check_models.py
~~~

Omit the host selector on each verifier for the full run. The census accepts, for example, the arguments “--family rigid --mask 63” to recover a specific optimal subset. All split trees are supplied. Seven representative LRATs are supplied, one per construction. For the remaining instances the default SAT verifier generates and replays the full LRAT in a temporary directory using the CaDiCaL bundled with Lean. To retain all independent SAT proofs, run the following from the experiment directory.

~~~sh
python3 -B certify.py generate --data /tmp/erdos530-hunt-lrat
python3 -B certify.py verify --data /tmp/erdos530-hunt-lrat
~~~

The witnesses, exact finite upper bounds and census counts are computer-checked. Propositions 1–4 and the family classifications are proved on paper. The repository audit at base e3cef0c passed 9,630 build jobs and checked 11,352 existing Lean theorems. The search leaves open whether every middle-range input admits a fixed gain over $c_0$, and whether a restriction of positive relative size always passes one of the structural tests.

The October 2026 sidon-palomar report is the earliest proof of the $2/(3\sqrt3)$ coefficient located in the available sources. It supplies the class-count and fibre-doubling background. Park gives the independent Ruzsa-template proof, Bailleul–Riblet the earlier compression and Singer-covering argument, and Phal–Gemini an asymptotic upper bound below one. These four sources were consulted offline. Literature priority beyond them remains unchecked. [October report, §§1, 7, 9](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
