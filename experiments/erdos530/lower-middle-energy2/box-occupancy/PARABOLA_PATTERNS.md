# Bernoulli patterns and a full Sidon parabola after every shift

Let $p$ be an odd prime and $G=\mathbb F_p^2$. An intercept function $b:\mathbb F_p\to\mathbb F_p$ selects one graph for each slope $m$. Write
$$
P_{m,c}=\{(x,x^2+mx+c):x\in\mathbb F_p\},\qquad
I_b=\bigcup_{m\in\mathbb F_p}P_{m,b(m)},\qquad T_d=P_{0,d}.
$$
For disjoint sets of cells $E,O\subseteq G$, let $R_b(E,O)$ be the fraction of shifts $z\in G$ for which $(z+E)\cap I_b=\varnothing$ and $z+O\subseteq I_b$. Put $\alpha=1-e^{-1}$.

**Theorem.** There is a deterministic choice of $b_p$ for every odd prime such that, as $p\to\infty$, the following hold on the same sequence $I_p=I_{b_p}$.

1. For each fixed $K$, the maximum error $\delta_{p,K}$ in $R_{b_p}(E,O)$ from $(1-\alpha)^{|E|}\alpha^{|O|}$ tends to zero over all disjoint $E,O$ with $|E|+|O|\le K$.
2. The maximum line discrepancy $\sigma_p=\max_{\ell}\big||I_p\cap\ell|/p-\alpha\big|$ tends to zero over all affine lines, and $\|\mathbf 1_{I_p}-\alpha\|_{U^s(G)}\to0$ for every fixed integer $s\ge2$.
3. For every $p$ and every $D\subseteq\mathbb F_p$, the fraction of shifts $z$ with $z+T_d\subseteq I_p$ for some $d\in D$ is exactly $|D|/p$. Taking all $p$ offsets gives a size-$p$ Sidon set after every shift.

## Avoidance of a fixed mask

First take the $p$ intercepts $b(m)$ independent and uniform. For $B\subseteq G$ of size $k$, put $V_m=\{y-x^2-mx:(x,y)\in B\}$ and $r_m=|V_m|$. At slope $m$, precisely the $r_m$ intercepts in $V_m$ would hit $B$. The avoidance probability is therefore
$$
A(B)=\Pr_b[I_b\cap B=\varnothing]=\prod_m(1-r_m/p).
$$
For each $m$, group the cells of $B$ by their value in $V_m$. A nonempty group of size $n$ contributes $n-1$ to $k-r_m$ and $\binom n2\ge n-1$ colliding pairs. Two distinct cells with equal first coordinates have different values at every slope. For unequal first coordinates $x,x'$, the equation $m(x-x')=(y-x^2)-(y'-x'^2)$ has exactly one solution. Thus
$$
\sum_m(k-r_m)\le
\#\{\text{unordered pairs in }B\text{ with unequal first coordinates}\}
\le\binom{k}{2}.                                                    \tag{1}
$$
Write $C_k=\binom{k}{2}+k^2/2$. Replacing each factor $1-u$ by $e^{-u}$ costs at most $u^2/2$ for $0\le u\le1$, by Taylor's formula. A telescoping product of factors in $[0,1]$ accumulates at most the sum of these errors. Since $e^{-u}$ is $1$-Lipschitz on $[0,\infty)$, (1) gives the uniform estimate
$$
|A(B)-e^{-k}|
\le \tfrac12\sum_m(r_m/p)^2+\frac1p\sum_m(k-r_m)
\le C_k/p.                                                         \tag{2}
$$
The empty mask gives equality $A(\varnothing)=1$. At every single cell the exact occupation probability is $\alpha_p=1-(1-1/p)^p$, with $|\alpha_p-\alpha|\le1/(2p)$.

For fixed $z$, inclusion–exclusion on the required occupied cells gives the pattern probability $\sum_{S\subseteq O}(-1)^{|S|}A(z+(E\cup S))$. The main terms from (2) sum to $e^{-|E|}(1-e^{-1})^{|O|}$ by disjointness. Averaging over $z$ gives, for $k=|E|+|O|$,
$$
\left|\mathbb E_b R_b(E,O)-(1-\alpha)^{|E|}\alpha^{|O|}\right|
\le 2^{|O|}C_k/p.                                                   \tag{3}
$$
This uses the prescribed empty and occupied patterns of task `t-dac66e968b`. Here the product over independent intercepts provides the finite error in (2). [Prescribed patterns of plane images](LOCAL_PATTERNS.md)

## Simultaneous control of patterns and lines

If $b,b'$ differ in one intercept, the symmetric difference $I_b\mathbin\triangle I_{b'}$ lies in the union of the old and new graphs and has size at most $2p$. A shift can change its pattern indicator only if $z+u$ belongs to this difference for some $u\in E\cup O$. There are at most $2kp$ such shifts, so the change in $R_b(E,O)$ is at most $2k/p$.

Write $L_b(\ell)=|I_b\cap\ell|/p$. Each graph meets a vertical line once and a nonvertical line in at most two points, by the quadratic equation for the first coordinate. Newly occupied points on $\ell$ belong to the new graph, and lost points belong to the old graph. Thus the absolute **net** change in the count is at most one on a vertical line and two on a nonvertical line. Also $\mathbb E_b L_b(\ell)=\alpha_p$ for every line by the single-cell formula.

For independent coordinates with bounded changes $c_m$, the two-sided bounded-differences inequality for a statistic $F$ is
$$
\Pr\big(|F-\mathbb EF|>t\big)\le 2\exp\!\left(-2t^2/\sum_m c_m^2\right).
$$
Indeed, reveal the intercepts in order. Each centered conditional-expectation increment lies, given its past, in an interval of length at most $c_m$, by averaging over the same remaining coordinates. Its log moment-generating function is at most $\lambda^2 c_m^2/8$. To see this, its value and first derivative at zero vanish, and its second derivative is a variance under exponential tilting, at most $c_m^2/4$ by measuring squared distances from the interval midpoint. Iterating the conditional bounds and optimizing the exponential Markov estimate in $\lambda$ gives the displayed inequality for the two tails.

For $K\ge1$, the number of disjoint labelled patterns of total size at most $K$ is $\sum_{j=0}^K\binom{p^2}{j}2^j\le(K+1)(2p^2)^K$. There are $p^2$ nonvertical and $p$ vertical affine lines. Let $H_{p,K}(t)$ be the event that some such pattern frequency or some line density differs from its own mean by more than $t$. Using the $p$ independent intercepts and then summing the tail bounds gives
$$
\Pr(H_{p,K}(t))\le
 2(K+1)(2p^2)^K e^{-pt^2/(2K^2)}
 +2p^2e^{-pt^2/2}+2p e^{-2pt^2}.                                  \tag{4}
$$
The empty pattern is constant.

Take $t=p^{-1/4}$ and $K_p=\max(1,\lfloor(\log_2 p)/4\rfloor)$. The first term in (4) tends to zero because its prefactor has logarithm $O((\log p)^2)$ while its negative exponent has magnitude at least a constant times $\sqrt p/(\log p)^2$. The line terms tend to zero as well. For each prime, take the lexicographically first intercept vector outside $H_{p,K_p}(t)$, using the residues $0,\ldots,p-1$ in order, and take the zero vector if the event covers all vectors. This is a finite selection rule because the means used in $H_{p,K_p}(t)$ are rational averages over intercept vectors. For all sufficiently large primes a vector outside the event exists. Equations (2)–(4) then give
$$
\delta_{p,K_p}\le p^{-1/4}+2^{K_p}C_{K_p}/p,\qquad
\sigma_p\le p^{-1/4}+1/(2p).
$$
Here $2^{K_p}C_{K_p}/p=O(p^{-3/4}(\log p)^2)$, and $K_p$ eventually exceeds any fixed $K$. This proves the pattern and line conclusions for a single deterministic sequence.

The line estimate also controls the occupied-cell tests in task `t-c37bd7bc8c`. For any nonzero linear form $\lambda:G\to\mathbb F_p$ and $S\subseteq\mathbb F_p$, summing over the disjoint level lines gives
$$
\left|\frac{|I_p\cap\lambda^{-1}(S)|}{p^2}-\alpha\,\frac{|S|}{p}\right|
\le\sigma_p\,\frac{|S|}{p}.
$$
In particular, the complement of an invertible affine image of $\mathbb F_p\times\{u^2:u\in\mathbb F_p\}$ consists of $(p-1)/2$ parallel lines. Its occupied fraction of the whole plane is $\alpha(p-1)/(2p)+O(\sigma_p)$ uniformly in the affine image. A singular affine image lies in a line and leaves at least $(\alpha-\sigma_p)(1-1/p)$ of all plane cells occupied outside it, by summing the other $p-1$ parallel lines. [Occupied cells outside affine square strips](UNIFORM_SQUARE_STRIP.md)

## Centered Gowers norms

Fix $s\ge2$, put $\Omega=\{0,1\}^s$, $v=2^s$, and write $\omega\cdot h=\sum_i\omega_i h_i$ for uniform independent directions $h_i\in G$. For the real function $g=\mathbf1_{I_p}-\alpha$, the normalized $U^s$ norm satisfies
$$
\|g\|_{U^s(G)}^v=\mathbb E_{h,x}\prod_{\omega\in\Omega}g(x+\omega\cdot h).
$$
The average is nonnegative. For fixed first $s-1$ directions, the average over $x,h_s$ is the square of the mean of the corresponding $(s-1)$-cube product, since $x,x+h_s$ are independent uniform points.

Two distinct indices give the same vertex with probability $1/p^2$ over $h$, since their difference has some coefficient $\pm1$ and all other directions can be fixed. The fraction of direction tuples with any repeated vertex is at most $\binom v2/p^2$. On those tuples the absolute cube product is at most one.

For every other $h$ and $S\subseteq\Omega$, write $B_S=\{\omega\cdot h:\omega\in S\}$. Its size is $|S|$. Expanding the product, the term indexed by $S$ contributes $(-\alpha)^{v-|S|}R_{b_p}(\varnothing,B_S)$ after averaging over $x$. Replacing $R_{b_p}(\varnothing,B_S)$ by $\alpha^{|S|}$ gives total $(\alpha-\alpha)^v=0$. Uniformity over the masks gives the deterministic bound
$$
0\le\|g\|_{U^s(G)}^v\le(1+\alpha)^v\delta_{p,v}+\binom v2/p^2.
$$
For every fixed $s$ the right side tends to zero on the sequence already chosen. This applies the centered cube expansion of task `t-dac66e968b`. [Cube estimates for projected digit samples](LOCAL_PATTERNS.md#centered-cube-averages-and-additive-phases)

## The unique full offset

Fix any $b$. If $c\ne b(m)$, the graph $P_{m,c}$ misses the selected graph at its own slope. Each of the other $p-1$ selected graphs meets it at just one first coordinate, by subtracting their equations. They cover at most $p-1$ of its $p$ points. Thus $P_{m,c}\subseteq I_b$ holds exactly when $c=b(m)$. For $z=(a,h)$, substituting $x-a$ for the original first coordinate gives
$$
z+T_d=P_{-2a,\,a^2+h+d},\qquad
z+T_d\subseteq I_b\ \Longleftrightarrow\ d=b(-2a)-a^2-h.
$$
For each $a$, the successful offset runs bijectively through $\mathbb F_p$ as $h$ varies. Hence precisely $p|D|$ of the $p^2$ common shifts have a full translate from $D$, including zero for the empty list. The list may be chosen after $b$ and is held fixed across shifts. With $D=\mathbb F_p$, each shift admits exactly one full offset.

Each $T_d$ is a translate of the strict Sidon parabola in Proposition 7.2 of the October sidon-palomar report. The sum of two parabola points gives the sum and the sum of squares of their first coordinates. As $2$ is invertible, these determine the product and hence the unordered pair, with multiplicities. Translating preserves this property. The October report also contains the earliest full proof of the $2/(3\sqrt3)$ lower coefficient found in the offline collection. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L799) · [Lean Sidon parabola](../../../../ErdosSwarm/Erdos530Parabola.lean) · [Attribution record](../../CITATIONS.md)

The exact fraction $|D|/p$ counts **full containment**. For $0<\tau<1-\alpha$ it gives a lower bound for the fraction of shifts at which some $d\in D$ has $\big||I_b\cap(z+T_d)|/p-\alpha\big|>\tau$. For example, $b\equiv0$ fills every column with first coordinate $x\ne0$ and contains only $(0,0)$ in the remaining column. Every partial template then has $p-1$ occupied points. For a single offset and all sufficiently large $p$, every shift gives a deviation exceeding $\tau$, while the full fraction is $1/p$.

One can choose the intercepts so every unselected affine parabola has density $\alpha+o(1)$ uniformly while retaining the pattern and line bounds. On that sequence the fraction of shared shifts with discrepancy exceeding any fixed $0<\tau<e^{-1}$ equals $|D|/p$ for all sufficiently large $p$. [Affine parabola estimates and exact orientation counts](AFFINE_PARABOLAS.md)

The construction concerns finite plane sets. For a fixed eligible digit sample $X\subseteq\{0,\ldots,7\}^r$ and a uniform linear projection $L$, the shared-shift question for a list of order $p$ chosen after observing $L(X)$ remains open. [Projection and shared-shift question](POISSON.md#simultaneous-concentration-for-a-list-of-translated-sidon-templates)

## Exact intersection law for one candidate graph

Let $F$ be any finite field of order $q$. Replace $x^2$ by an arbitrary common profile $f(x)$ and fix a candidate graph $G_f(m,c)$. Write $H_b$ for the set of its abscissas covered by the union. The graph meets the union in $|H_b|$ points. When $b(m)=c$, all $q$ points are covered. There are $q^{q-1}$ such intercept functions.

When $b(m)\ne c$, the graph at each other slope $n$ crosses the candidate at $x_n=(b(n)-c)/(m-n)$. Conversely, assigning $x_n$ determines $b(n)=c+(m-n)x_n$. Thus $H_b=\{x_n:n\ne m\}$, and the list of crossings runs over all $q^{q-1}$ ordered lists for each of the $q-1$ choices of $b(m)$. In particular, for every $S\subseteq F$,
$$
\#\{b:b(m)\ne c,\ H_b\subseteq S\}=(q-1)|S|^{q-1},\qquad
\#\{b:b(m)\ne c,\ H_b=S\}=(q-1)\sum_{T\subseteq S}(-1)^{|T|}|S\setminus T|^{q-1}.
$$
The second formula excludes every list missing a site of $S$ by inclusion–exclusion. For $0\le k<q$, summing over the $\binom qk$ possible covered sets gives the unconditional count
$$
\#\{b:|H_b|=k\}=\binom qk(q-1)\sum_{j=0}^k(-1)^j\binom kj(k-j)^{q-1}.
$$
At $k=q$ only the selected graphs contribute. Lean proves the bijection, both set counts and the unconditional distribution for arbitrary $f$, including characteristic two. [Finite intersection theorems](../../../../ErdosSwarm/Erdos530ParabolaCrossings.lean)

For a fixed candidate graph, the rows below count intercept functions by the number of covered points. Direct enumeration used every common profile in fields of orders $2$, $3$ and $4$, and the zero and quadratic profiles over $\mathbb F_5$. In each case the checker tested every intercept function, candidate graph and abscissa mask. [Exact checker](check_parabola_crossings.py) · [Root-import fixture](CheckParabolaCrossings.lean)

| Field | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $\mathbb F_2$ | 0 | 2 | 2 | | | |
| $\mathbb F_3$ | 0 | 6 | 12 | 9 | | |
| $\mathbb F_4$ | 0 | 12 | 108 | 72 | 64 | |
| $\mathbb F_5$ | 0 | 20 | 560 | 1,440 | 480 | 625 |

## Verification

The asymptotic estimates and the simultaneous deterministic choice above are proved on paper. The avoidance product, the full-graph equivalence, the shift criterion and the $p|D|$ count are Lean-checked in companion task `t-24227defc8` as `card_disjoint_graphUnion`, `graphSlice_subset_graphUnion_iff`, `vadd_verticalParabola_subset_iff` and `card_full_shifts`. [Finite union identities](../../../../ErdosSwarm/Erdos530ParabolaUnion.lean)

Run these commands from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_parabola_patterns.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_parabola_crossings.py
./scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckParabolaCrossings.lean
~~~

The checker enumerates every one of the $27$ intercept functions on $\mathbb F_3$. It verifies (1) and the exact avoidance product on all $512$ masks, and compares inclusion–exclusion with direct membership on all $3^9=19{,}683$ empty, occupied or unspecified labellings. For $E=\{(0,0)\}$ and $O=\{(1,0),(0,1)\}$ it counts the following numbers of shifts among the nine possible. [Exact checker](check_parabola_patterns.py)

| Successful shifts | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Intercept functions | 3 | 9 | 9 | 6 |

The mean successful fraction is $45/(27\cdot9)=5/27$. Direct intersection gives the following histogram on each of the twelve lines. Every line has mean density $19/27$.

| Line type | 0 occupied | 1 occupied | 2 occupied | 3 occupied |
|---|---:|---:|---:|---:|
| Each vertical line | 0 | 3 | 18 | 6 |
| Each nonvertical line | 1 | 3 | 15 | 8 |

All $81$ single-intercept changes satisfy the line bounds. Testing actual translated point sets for all eight offset lists gives $0,3,6,9$ successful shifts at list sizes $0,1,2,3$, respectively, for every intercept function. The checker also verifies all coefficients of the centered cube expansion on these sets. Of the $81$ order-two direction tuples, $33$ have repeated vertices. All $729$ order-three direction tuples have repeated vertices. These finite values are exact enumerations.
