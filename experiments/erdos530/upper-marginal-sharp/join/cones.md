# The lifted rank facet on odd antihole cones

**Theorem [proved on paper].** Let $U$ be the vertices of a cycle $H=C_{2k+1}$ with $k\ge3$. Form the cone $G=\bar H\vee K_1$ by adjoining a vertex $h$ adjacent to all of $U$. Retain each vertex independently with probability $\pi_v\in[0,1]$. Given the retained set $X$, choose a maximum-cardinality independent set $F(X)$ of $G[X]$, allowing arbitrary randomized tie-breaking. Write $\gamma_v=\Pr(v\in F(X\cup\{v\}))$ and $x_v=\pi_v(2-\pi_v)\gamma_v^2$. Then

$$
x(U)+2x_h\le2,\qquad x(U)=\sum_{v\in U}x_v.
$$

Together with the clique inequalities, this proves $(C_{\max})$ on $G$, meaning that $x$ lies in $\operatorname{STAB}(G)$, the convex hull of the independent-set indicators. The seven-vertex rim also has an earlier certificate covering all independent-set rules. [Join facets and the seven-vertex rim, §§1 and 5d](NOTES.md)

The #530 roadmap relates this marginal inequality to the size of a guaranteed Sidon subset, for which Phal and Gemini gave an upper bound below $\sqrt N$. The 3 October sidon-palomar report gives the earliest proof in the supplied sources that doubles Bailleul–Riblet's lower coefficient to $2/(3\sqrt3)$. Park proved it independently. [#530 roadmap](../../ROADMAP.md) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)

## Split averages [proved]

First give the rim positive weights $a_v$ and the hub weight $t>0$. Take distinct vertex weights and distinct cycle edge sums $a_u+a_v$. Among the independent sets of maximum cardinality choose the heaviest. On a rim set $Y$, this rule $f$ selects the heaviest cycle edge contained in $Y$, or the heaviest vertex if there is no edge, with $f(\varnothing)=\varnothing$. On the cone the only additional nonempty independent set is $\{h\}$. Thus $F(Y\cup\{h\})$ selects the hub exactly when $Y$ is independent in $H$ and every $a_v$ on $Y$ is less than $t$. In all other cases with the hub present it selects $f(Y)$. [Wheel rule and domination, §§2–3](wheels.md)

Take two independent copies $A,B$ of the retention. A pattern prescribes $e_v\in\{0,1,2\}$, the number of copies containing $v$. Put $R=\{v:e_v>0\}$ and $O=\{v:e_v=1\}$. A split assigns each vertex of $O$ to one of the copies. Write $\Gamma_F(Z)=\{v:v\in F(Z\cup\{v\})\}$ and $K=R\cap\Gamma_F(A)\cap\Gamma_F(B)$. Let $\mu(e)$ be the average of $|K\cap U|+2\mathbf1_{\{h\in K\}}$ over the $2^{|O|}$ splits.

Forcing $v$ makes its pivot event independent of its own retention. Independence of the two copies gives $\Pr(v\in K)=\pi_v(2-\pi_v)\gamma_v^2$. All splits of a pattern have the same probability. The probability of the pattern is the tensor Bernstein basis polynomial $\prod_v\binom{2}{e_v}\pi_v^{e_v}(1-\pi_v)^{2-e_v}$. Consequently the Bernstein coefficient of $2-x(U)-2x_h$ at $e$ is $2-\mu(e)$. It suffices to bound $\mu(e)$ on every pattern. [Two-copy formula and locality, §0](../alpha2/NOTES.md)

**Patterns with a hub split.** Suppose some split $(A_0,B_0)$ has $h\in K$. Forcing the hub in both copies wins. Hence $A_0\cap U$ and $B_0\cap U$ are cliques of $\bar H$ and their union is $R\cap U$. Adjoin the hub to each and call the resulting cone cliques $C_1,C_2$. Keep these two cliques fixed. At **every** split of this pattern,

$$
|K\cap U|+2\mathbf1_{\{h\in K\}}\ \le\ |K\cap C_1|+|K\cap C_2|.
$$

Every supported rim vertex is covered, and the hub is counted twice. Lemma C gives $\mathbb E_{\rm split}|K\cap C|\le1$ for each fixed clique $C$. The generic rule has the consistency used in its proof, since removing unselected vertices preserves the unique winner. Adding the two estimates gives $\mu(e)\le2$. The two rim cliques are independent in $H$, so this pattern omits a rim vertex since the full odd cycle requires three colours. This use of a single witness split to choose both cliques is due to cx-north-wren (task thread, entry 48561). [Clique swap, Lemma C](../alpha2/NOTES.md#2-lemma-c-cliques-of-g-split-by-split-proved)

**Patterns without a hub split.** For every $Z$, $\Gamma_F(Z)\cap U\subseteq\Gamma_f(Z\cap U)$, because any forced rim vertex selected by the cone belongs to the rim winner. The hub term vanishes on every split. Dropping the hub assignment leaves a uniform split of the rim pattern, so $\mu(e)$ is bounded by the rim split average. For full rim support, S7 bounds this average by two for every strict edge-first order on $C_{2k+1}$ with $k\ge3$, including the order induced by $a$. For proper support, the induced cycle subgraph is a disjoint union of paths. Its two colour classes are cliques of $\bar H$ covering the support, and Lemma C again bounds their total average by two. This proves the coefficient bound, and hence the facet at every $\pi$, for generic maximum-cardinality rules. [S7 on cycles and proper supports, §4](../alpha2/D.md#4-consequence-for-odd-antiholes)

## Arbitrary maximum-cardinality rules [proved]

Fix $\pi$ and write $p_v=\Pr(v\in F(X))=\pi_v\gamma_v$ for a randomized rule. Give the facet weights $w_v=1$ on $U$ and $w_h=2$. Put $d_v=w_v(2-\pi_v)/\pi_v$ for $\pi_v>0$, and $d_v=0$ for $\pi_v=0$. Its left side is $L(p)=\sum_v d_vp_v^2$, including at the boundary.

Set $b_v=d_vp_v$. Perturb $b$ to positive generic weights, preserving every strict comparison by $b$ between independent sets of the same cardinality. This is possible since there are finitely many comparisons and tie hyperplanes. The resulting generic rule, with marginals $q$, maximizes $b$-weight among maximum-cardinality choices on each $X$. Taking expectations and using Cauchy–Schwarz gives

$$
L(p)=b\cdot p\le b\cdot q=\sum_v d_vp_vq_v
\le \sqrt{L(p)L(q)}.
$$

The split proof gives $L(q)\le2$. If $L(p)>0$, divide by $\sqrt{L(p)}$ and square. The case $L(p)=0$ is immediate. The same argument with $w=\mathbf1_C$ transfers the bound $x(C)\le1$ from Lemma C to every randomized maximum-cardinality rule. The odd antihole is described by nonnegativity, its clique inequalities and its rank inequality. The join facet formula with $K_1$ lifts the rim cliques to cliques containing $h$ and lifts the rank facet to $x(U)+2x_h\le2$. These inequalities give the asserted membership in $\operatorname{STAB}(G)$. [Maximum-rule marginal argument, §4](wheels.md#4-the-theorem-proved) · [Antihole inequalities, §4](../alpha2/D.md#4-consequence-for-odd-antiholes) · [Join facet formula, Theorem J(c)](NOTES.md#1-stable-sets-and-facets-of-a-join-proved)

## Exact checks on sampled rules [computation]

The checker uses integer vertex weights with distinct vertex values and edge sums. The hub weight cycles through three positions, above all rim weights, below all rim weights, and strictly between two rim weights. Repeated winner tables are counted once. For each rule the checker verifies rim domination and the hub characterization on every forced input, which tests the two one-copy conditions for every ordered split. It computes all pattern averages for the rim, the weighted cone facet, and every maximal cone clique. Every witness clique is contained in a maximal one. [Checker](cone_check.py)

To obtain all coefficients, for each vertex $v$ take the Boolean table $g_v(Z)=\mathbf1_{\{v\in\Gamma_F(Z)\}}$. The recursion counts ordered pairs with $g_v(A)g_v(B)=1$, splitting on the last coordinate of $A$ and $B$. States $00$, $01$ or $10$, and $11$ give the blocks for $e_i=0,1,2$, respectively. Entries with $e_v=0$ are discarded. Each pattern has denominator $2^{|O|}$. Counts occupy separate 16-bit fields. Since $K\subseteq F(A)\cup F(B)$, each split has facet weight at most four, and $4\cdot2^{12}<2^{15}$ leaves a spare bit per field for comparisons. For the first rule at each length, a separate enumeration visits the splits explicitly and agrees on every coefficient. The Bernstein sum also agrees with a direct evaluation at $\pi_j=(j+1)/(n+2)$ for $j=0,\ldots,n$. [Oriented split enumeration](../linegraph/lg_check.py) · [Direct retention marginals](wheel_check.py)

| Rim length $n$ | Distinct rules | Patterns | Ordered splits counted | Patterns with a hub split | Least coefficient | Log |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 5 | 1 | 729 | 4,096 | 2 | $-1/8$ | [Five-rim control](logs/cone_5.log) |
| 7 | 504 | 3,306,744 | 33,030,144 | 113,440 | 0 | [Seven-rim control](logs/cone_7.log) |
| 9 | 511 | 30,174,039 | 535,822,336 | 556,068 | 0 | [Nine-rim run](logs/cone_9.log) |
| 11 | 500 | 265,720,500 | 8,388,608,000 | 2,724,586 | 0 | [Eleven-rim run](logs/cone_11.log) |

On the positive rows the pattern supported only at the hub with $e_h=2$ attains zero slack. For $n=5$, the cycle is isomorphic to its complement and the cone is $W_5$. With rim weights $(486850,341915,87249,239551,586191)$ and $t=1$, the pattern $(1,1,1,1,1,0)$ gives split average $68/32=17/8$ and coefficient $-1/8$. The negative control exits 1. Subdivision gives a separate certificate of the facet itself on $W_5$. [Wheel control, §5](wheels.md) · [Five-wheel certificate](../antihole/NOTES.md)

Run from this directory with Python 3 and its standard library. The three positive runs exit 0. Each log includes the SHA-256 of the ordered rules' weighted split-count tables as 16-bit little-endian integers.

    python3 -ISB cone_check.py 5
    python3 -ISB cone_check.py 7 --samples 512 --seed 530
    python3 -ISB cone_check.py 9 --samples 512 --seed 530
    python3 -ISB cone_check.py 11 --samples 500 --seed 530
