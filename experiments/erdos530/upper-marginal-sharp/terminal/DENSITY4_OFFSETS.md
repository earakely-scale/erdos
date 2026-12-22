# Repeated translation gaps bound isolated wheels in Erdős #530

**[paper proof]** Group isolated five-wheel components of the terminal graph into pools, each consisting of translates of one labelled wheel. Suppose the translation offsets in every pool belong, after a pool-specific shift, to a common set. Let $\rho$ be the fraction of occupied entries in the pool-by-offset table. If the pools average at least two wheels each, their total number of wheels satisfies
$$
t\le \rho^{-2}\left[6(T+2b)+8\left(\frac{V-1}{6}+\frac{2b}{3}\right)\right]. \tag{1}
$$
Here $T,V$ are the pair and vertex thresholds of rules 4 and 5, and $b$ bounds the final stored-triple degree on wheel vertices. For either threshold table, fixed positive $\rho$ gives $t=O(m^{3/8})$ at $L=\lceil m^{1/8}\rceil$. Offsets may have arbitrary spacings, and different pools may use different wheel patterns and overlap spatially.

**[open]** This answers P6(b) for the specified class, including a single near-Sidon block with this internal structure. An unrestricted near-Sidon block or non-block host with $\Theta(m)$ isolated wheels remains open. DENSITY3 uses the spacing of block indices, P6b controls cross-block edges, and P6a tests non-dilation pools. Here the restriction concerns the translations *within* the pools. [DENSITY3](DENSITY3.md), [P6b](DENSITY4_CROSS.md), [P6a](DENSITY4_RANDOM.md)

## Translation gaps and terminal loads [paper proof]

Take any terminal run of the five rules on integers in $[1,M]$. Select $t$ distinct connected components isomorphic to the five-wheel (five rim vertices and a hub). Partition them into $k$ nonempty pools. Pool $j$ has a six-point pattern $P_j$ with minimum zero and a fixed wheel graph on its six labels. Its wheels are $x+P_j$ for $x$ in a finite set $X_j$ of integer origins, with the same labelled edges in each translate. Write $w_j=|X_j|$. Other terminal components are allowed. Use the ordinary thresholds $(B,T,V)=(L^2,L^2,L^3)$ or the final thresholds $(8L^2,16L^2,1024L^3)$ for rules 3, 4 and 5. Ineligibility of rule 3 gives $b=B-1$ as a universal choice. One may take $b=0$ when there are no stored triples. [Rule table and updates](reach_fastrefine.py)

Let $r_d$ count pairs of wheel origins in the **same pool** at distance $d>0$, summed over pools. Put
$$
N=\sum_d r_d=\sum_j\binom{w_j}{2},\quad
D=|\{d:r_d>0\}|,\quad S=\sum_d r_d^2,\quad
u=2N/t,\quad C=\frac{V-1}{6}+\frac{2b}{3}.
$$
For $N>0$ the finite estimate is
$$
N^2/D\le S\le 3N+tC,\qquad
t\le D\left(\frac{6}{u}+\frac{4C}{u^2}\right). \tag{2}
$$

1. At a fixed gap $d$, two distinct origin pairs either use four wheels or share a wheel. Each pair $(x,x+d)$ has at most two partners sharing a wheel, the pairs immediately before and after it at step $d$ in the same pool. Thus the number $A$ of unordered overlapping pair-of-pairs summed over $d$ is at most $N$. The number $J$ of disjoint ones satisfies $2J=S-N-2A\ge S-3N$.
2. For each disjoint pair-of-pairs choose one label for the two wheels of the first pair and one label for the two of the second. There are $6^2=36$ choices. In each pair the coordinates of the chosen sites differ by $d$, so the four distinct sites form an additive four-set. All lie in different components. A sorted additive four-set $a<b'<c<e$ satisfies $a+e=b'+c$. Its only equal-positive-difference pairings are $(a,b'),(c,e)$ and $(a,c),(b',e)$. A pairing recovers the wheels and the chosen labels from the sites. Consequently the number $Q$ of distinct four-sets represented this way satisfies $9(S-3N)\le18J\le Q$.
3. Rule 5 gives at most $V-1$ active four-sets per wheel vertex. Counting the four incidences of each active member of $Q$ gives at most $6t(V-1)/4$ such members. A dead member is edge-free and all its sites survive, so it contains a stored triple. The killing triple persists because triples are dropped only upon removal of a site or insertion of an edge inside them. There are at most $6tb/3$ stored triples entirely on wheel sites. Three integers $a,b',c$ have at most three completions to an additive four-set, namely $a+b'-c,a+c-b',b'+c-a$. Thus at most $6tb$ members of $Q$ are dead. This uses the local termination tests and the updates, independently of edge origins or the tie order. [Persistence argument](BARRIER.md#2-paper-proof-the-per-label-cap)
4. Combining the last two steps gives $S\le 3N+tC$. Cauchy–Schwarz over the $D$ occurring gaps gives $N^2\le DS$. Substitution of $N=tu/2$ gives (2).

## Which layouts have a sublinear bound? [paper proof]

Choose integer shifts $z_j$ and a finite set $Y$ with $X_j-z_j\subseteq Y$ for every pool. Set $s=|Y|$, $w=t/k$ and $\rho=w/s$. These shifts leave every within-pool gap unchanged, so $D\le\binom{s}{2}$. Also $u=\sum_j w_j^2/t-1\ge w-1$. For $w\ge2$, substitution of $u\ge w/2$ and $D\le w^2/(2\rho^2)$ in (2) gives $t\rho^2\le6w+8C$.

Fix a rim nonedge $P$ in one wheel of pool $j$. Its translate $P_i$ in every other wheel makes $P\cup P_i$ an edge-free additive four-set through $P$. Rule 4 permits at most $T-1$ active ones. Each dead one contains a stored triple meeting $P$. Different $i$ give four-sets meeting only in $P$, so these triples are distinct and number at most $2b$. Hence $w_j\le T+2b$. This proves (1).

With $m=\sqrt M$ and either table, $T,B=\Theta(m^{1/4})$ and $V=\Theta(m^{3/8})$. For any density fixed in advance as $\rho\ge c m^{-\gamma}$ with $c>0$ and $0\le\gamma<5/16$, (1) gives exponent $3/8+2\gamma<1$. For example, if every pool has at least $m^{1/8}$ wheels and the shifted offsets all lie in a set of size $s\le K m^{1/8+\gamma}$ for a fixed $K>0$, then $\rho=w/s\ge K^{-1}m^{-\gamma}$. A family with $t\ge c' m$ and $w\ge2$ needs $\rho=O(m^{-5/16})$ for **every** choice of shifts.

Equation (2) also applies to pools with unrelated offsets. For example, suppose every pool has at least $c m^{1/4}$ wheels and its origins lie in an interval of length at most $C_0m$, where $c,C_0>0$ are fixed. The intervals may be anywhere in $[1,M]$. Then $u\ge c m^{1/4}-1$, $D\le C_0m$, and (2) gives $t=O(m^{7/8})$ for both tables. Without the interval restriction, solving (2) for $D$ shows that a linear packing with pools this full still requires $D=\Omega(m^{9/8})$ distinct origin gaps.

**Comparison with the elementary bounds.** In the triple-free case P6 compares $t\le kT$ and $5t\le(T+O(\Delta))H$ for pattern width $H$ and terminal maximum degree $\Delta<L$. Set $q=\lfloor m^{1/5}\rfloor$ and consider $k=q$ pools using all $q$ offsets. Take the six-point ruler $(0,1,3,7,15,31)$ scaled in pool $j$ by $32q+j$, $1\le j\le q$. Then $H=31\cdot33q$. The two elementary bounds allow the proposed $t=q^2$ since their right sides grow as $m^{9/20}$, while (1) permits only $O(m^{3/8})$. The coordinates themselves fit in $[1,M]$ by putting each wheel in its own cell of length $H+1$, with origin $1+(j-1)(H+1)+a k(H+1)$ for $0\le a<q$. This is a comparison of necessary conditions for termination. It proves an improvement even when the patterns are different and the elementary per-pool cap has slack. DENSITY2's general construction attains $\Theta(m^{19/24}(\log m)^{-1/3})$, so that construction cannot have offset density bounded below along its asymptotic family. [DENSITY2](DENSITY2.md)

## Replay [exact computation]

The checker imports DENSITY3's builders and all eleven rows of parameters and runs the same lexicographic refiner. For each terminal six-vertex component it checks the accepted wheel certificate, groups the wheels by normalized pattern, and takes their leftmost sites as origins. It counts $J$ from the origin gaps and independently scans the actual four-sets for both possible difference pairings. It asserts $36J$ representations, the bound on their multiplicities, the local loads and both inequalities. All eleven rows are translate layouts. Subtracting the least origin in each pool yields the common offset set used for those rows. [Baseline](density3_check.py), [checker](density4_offsets.py), [full log](density4_offsets.log)

The additional ordinary-table control at $L=6$ has three patterns using respectively five, four and five entries of the same six offsets. A *rectangle* is a pair of rows and two offsets present in both. Its 36 choices of labels give distinct four-sets, and the wheel identities recover the rectangle. Here the 12 rectangles give 432 four-sets. The run makes 30 rule-4 Yes queries followed by one rule-5 Yes. The latter stores triples that kill two of the 432, leaving 430 active. Since it is the last query, the checker reconstructs its triples from the initially additive four-sets through the queried site whose other three sites survive edge-free. It enumerates their three possible completions and checks the active and killed counts separately.

A parameter check at $L=6$, $k=s=T$ and full occupancy gives $kT=1296$ ordinary and $331776$ final. Both meet the elementary width inequality. Formula (1), even with $b=B-1$, gives $3328/3$ and $910024/3$ respectively and excludes both.

The original replay took 121.12 seconds with peak RSS 2,816,672 KiB. The reviewer's replay took 196 seconds with peak RSS 2,818,016 KiB and reproduced the log byte for byte. Run in this directory with the Python standard library.

~~~sh
python3 -IB density4_offsets.py > /tmp/density4_offsets.log
cmp density4_offsets.log /tmp/density4_offsets.log
~~~

## Relation to Erdős #530 [paper proof, cited background]

The estimates above concern components of the auxiliary terminal graph. For the Sidon-subset problem itself, Phal and Gemini proved a strict gap below coefficient one. Bailleul and Riblet obtained the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ among the supplied sources is the October 2026 sidon-palomar report, followed by Park's independent proof. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
