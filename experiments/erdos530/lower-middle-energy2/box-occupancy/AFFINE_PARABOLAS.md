# Intersection density on affine parabolas

Let $p$ be an odd prime, $V=\mathbb F_p^2$, $P=\{(x,x^2):x\in\mathbb F_p\}$ and $T_d=P+(0,d)$. For a function $b:\mathbb F_p\to\mathbb F_p$, select one graph at each slope and take their union,
$$
G(m,c)=\{(x,x^2+mx+c):x\in\mathbb F_p\},\qquad
\mathcal S_b=\{G(m,b(m)):m\in\mathbb F_p\},\qquad I_b=\bigcup_{C\in\mathcal S_b} C.
$$
Write $\mathcal C_p$ for all invertible affine images of $P$ and $\alpha=1-e^{-1}$. The parabola is the strict Sidon set used in Proposition 7.2 of the October sidon-palomar report. The sum and the sum of squares of two field elements determine their product and their unordered pair, including multiplicities. Every invertible affine image preserves this property. The October report also gives the earliest full proof of the $2/(3\sqrt3)$ lower coefficient found in the offline collection. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794) · [Source record](../../CITATIONS.md)

**Theorem.** There exists a deterministic sequence $I_p=I_{b_p}$ such that, for all sufficiently large primes $p$,
$$
\max_{C\in\mathcal C_p\setminus\mathcal S_{b_p}}
\left|\frac{|I_p\cap C|}{p}-\alpha\right|
\le p^{-1/4}+\frac{3}{2p}.                                            \tag{1}
$$
On this sequence the translated frequencies of every bounded empty/occupied pattern converge uniformly to their Bernoulli values, all affine line densities converge uniformly to $\alpha$, and $\|\mathbf 1_{I_p}-\alpha\|_{U^s(V)}\to0$ for every fixed $s\ge2$. [Pattern and line estimates from task t-0c400f7c45](PARABOLA_PATTERNS.md)

Fix $0<\tau<e^{-1}$. For all sufficiently large $p$, the following probabilities are exact for **every** $D\subseteq\mathbb F_p$ fixed before sampling. In each row the event is that some listed template, translated by the same uniform $z\in V$, has intersection density with the indicated union differing from $\alpha$ by more than $\tau$. In the last two rows $U$ is uniform in $\mathrm{GL}_2(\mathbb F_p)$ and independent of $z$.

| Union | Templates before the shared shift | Probability |
|---|---|---:|
| $I_p$ | $T_d$ for $d\in D$ | $\lvert D\rvert/p$ |
| $UI_p$ | $T_d$ for $d\in D$ | $\lvert D\rvert/[p(p^2-1)]$ |
| $UI_p$ | $UT_d$ for $d\in D$ | $\lvert D\rvert/p$ |

## Two finite means

Choose the $p$ intercepts independently and uniformly. At any fixed point $(x,y)$, slope $n$ covers the point for the single value $b(n)=y-x^2-nx$. Thus every fixed $p$-point curve $C$ has the same unconditional mean density
$$
\alpha_p=\mathbb E_b\frac{|I_b\cap C|}{p}=1-(1-1/p)^p.
$$

For a fixed standard graph $G(m,c)$, condition on $b(m)\ne c$. The other intercepts are still independent and uniform. Each $n\ne m$ covers just the point of $G(m,c)$ with abscissa
$$
x_n=\frac{b(n)-c}{m-n}.
$$
Each of these $p-1$ abscissas is uniform on $\mathbb F_p$, since its defining affine map of $b(n)$ is bijective. Distinct slopes can choose the same abscissa. The hit count is the number of occupied bins after these $p-1$ independent draws, giving the conditional mean density
$$
\beta_p=\mathbb E_b\left[\frac{|I_b\cap G(m,c)|}{p}\,\middle|\, b(m)\ne c\right]
=1-(1-1/p)^{p-1}.
$$
Conditioning on $b(m)=c$ gives density one. In particular $\alpha_p=1/p+(1-1/p)\beta_p$. The crossing parametrization for an arbitrary common profile is Lean-checked in task t-17359c13ae. The finite full-graph criterion and shift count are Lean-checked in task t-24227defc8. [Crossing equivalence and intersection law](../../../../ErdosSwarm/Erdos530ParabolaCrossings.lean) · [Finite union identities](../../../../ErdosSwarm/Erdos530ParabolaUnion.lean)

The two centers differ by $(1-1/p)^{p-1}/p\le1/p$. Replacing the $p$ factors $1-1/p$ by $e^{-1/p}$ one at a time costs at most $p/(2p^2)$, using $0\le e^{-u}-(1-u)\le u^2/2$ for $0\le u\le1$. Hence $|\alpha_p-\alpha|\le1/(2p)$ and $|\beta_p-\alpha|\le3/(2p)$.

## Intersections with a single graph

Parametrize $C=UP+(h,k)$ by
$$
U=\begin{pmatrix}u&v\\ w&r\end{pmatrix},\qquad
x(t)=ut+vt^2+h,\qquad y(t)=wt+rt^2+k.
$$
The parametrization is injective. Its intersections with $G(m,c)$ correspond to the roots of
$$
F(t)=y(t)-x(t)^2-mx(t)-c .
$$
This polynomial has degree at most four, with quartic coefficient $-v^2$. For $v=0$, invertibility gives $u,r\ne0$, and its coefficients in descending order of degree are
$$
r-u^2,\qquad w-(2h+m)u,\qquad k-h^2-mh-c .
$$
Thus $F$ vanishes identically exactly when $v=0$, $r=u^2$, $m=w/u-2h$ and $c=k-h^2-mh$. In that case $C=G(m,c)$. For $C$ outside the standard family, $F$ is a nonzero polynomial for every $m,c$, so $|C\cap G(m,c)|\le4$. The bound is attained over $\mathbb F_7$ by $(t^2,t)$ and $G(0,0)$ at $t=0,1,2,4$.

The standard family is precisely the translation class of $P$, because $P+(a,h)=G(-2a,a^2+h)$, and each $(m,c)$ occurs for a unique $(a,h)$. To count all classes, let $H$ consist of the matrices $U$ with $UP$ a translate of $P$. If $v\ne0$, the abscissas $ut+vt^2$ agree at $t$ and $-u/v-t$. For odd $p$ some such pair is distinct, so $UP$ cannot be a graph over its abscissa. For $v=0$ the image is the graph of $(r/u^2)x^2+(w/u)x$. Equality with a standard graph at all $p\ge3$ abscissas forces equality of the quadratic coefficients. This also handles $p=3$, where a nonzero quartic may vanish as a function on the field. It follows that
$$
H=\left\{\begin{pmatrix}u&0\\ w&u^2\end{pmatrix}:u\ne0,\ w\in\mathbb F_p\right\},
\qquad |H|=p(p-1).
$$
This is the stabilizer of the translation class in $\mathrm{GL}_2$. The two matrix columns can be chosen in $(p^2-1)(p^2-p)$ ways, so there are $p^2-1$ translation classes. The only translation fixing $P$ is zero by the unique $(a,h)$ above. Conjugating translations by $U$ gives the same property for $UP$. Each class therefore has $p^2$ distinct translates and $|\mathcal C_p|=p^2(p^2-1)$.

## Uniform concentration on one sequence

Let $X_C=|I_b\cap C|/p$. For a standard graph, conditional on being unselected, moving one of the $p-1$ crossings changes the number of occupied bins by at most one. The two-sided bounded-differences inequality with $p-1$ changes bounded by $1/p$ gives
$$
\Pr(|X_{G(m,c)}-\beta_p|>t\mid b(m)\ne c)
\le 2\exp\!\left(-\frac{2p^2t^2}{p-1}\right).                       \tag{2}
$$
For a fixed $C$ outside the standard family, fix all selected graphs except the one at slope $n$. Relative to their union, each choice of $b(n)$ adds between zero and four points of $C$. Thus changing that intercept changes the **count** by at most four. Applying bounded differences with $p$ changes bounded by $4/p$ gives
$$
\Pr(|X_C-\alpha_p|>t)\le 2\exp(-pt^2/8).                            \tag{3}
$$
Both estimates use independent intercepts. [Bounded-differences proof](PARABOLA_PATTERNS.md#simultaneous-control-of-patterns-and-lines)

Multiply (2) by $\Pr(b(m)\ne c)=1-1/p$ before summing over the $p^2$ standard graphs. There are $p^2(p^2-2)$ curves outside that family. The probability of any unselected curve deviating from its respective finite mean by more than $t$ is at most
$$
2p^2(1-1/p)e^{-2p^2t^2/(p-1)}
+2p^2(p^2-2)e^{-pt^2/8}.                                             \tag{4}
$$
This tends to zero for $t=p^{-1/4}$.

Use the same intercepts for the pattern and line tests of task t-0c400f7c45. With $K_p=\max(1,\lfloor(\log_2p)/4\rfloor)$ and this $t$, its union bound gives probability $o(1)$ that any mixed pattern of size at most $K_p$ or any affine line differs from its finite mean by more than $t$. Adding (4) still gives $o(1)$. For each prime choose the lexicographically first intercept vector satisfying all these tests in residue order, using the zero vector if none exists. All sufficiently large primes admit a passing vector. The estimates for $\alpha_p,\beta_p$ now give (1).

For disjoint $E,O\subseteq V$, the mixed pattern frequency is the fraction of $z$ with $(z+E)\cap I_p=\varnothing$ and $z+O\subseteq I_p$. For every fixed $K$ its maximum error $\delta_{p,K}$ from $e^{-|E|}\alpha^{|O|}$ over $|E|+|O|\le K$ tends to zero, by the uniform mean estimate in the pattern proof and $K_p\to\infty$. Every line has mean density $\alpha_p$. For each fixed $s\ge2$ and $j=2^s$, the same proof bounds the centered Gowers norm to the power $j$ by $(1+\alpha)^j\delta_{p,j}+\binom{j}{2}/p^2$, allowing for repeated cube vertices. All three conclusions hold for the choices that satisfy (1). [Pattern means, line densities and cube bounds](PARABOLA_PATTERNS.md)

## Counting exceptional shared shifts

Fix $0<\tau<e^{-1}$ and take $p$ large enough that the right side of (1) is at most $\tau$. Every selected graph has density one and discrepancy $e^{-1}$. Equation (1) makes membership in $\mathcal S_{b_p}$ equivalent to a discrepancy exceeding $\tau$ among **all** affine parabolas.

For $z=(a,h)$, the translate $z+T_d=G(-2a,a^2+h+d)$ is selected precisely at $d=b_p(-2a)-a^2-h$. At fixed $a$ every offset occurs for exactly one $h$. Thus $p|D|$ of the $p^2$ common shifts give an exceptional member of $D$. This includes the empty list and the full field. The threshold on $p$ depends on $\tau$ and works for all $D$ simultaneously. [Lean full-shift count](../../../../ErdosSwarm/Erdos530ParabolaUnion.lean)

Under an invertible linear map $U$, the exceptional curves become $U\mathcal S_{b_p}$, since pulling an affine parabola back by $U$ preserves the intersection size. For a prescribed list $\{T_d:d\in D\}$, every shifted member is in the standard translation class. If $U\notin H$, all selected curves of $UI_p$ belong to a different class, and the conditional probability over $z$ is zero. For $U\in H$ one has
$$
U G(m,b_p(m))=G(w/u+um,\ u^2 b_p(m)).
$$
As $m$ varies these are again one graph at every slope. The shared-shift count gives conditional probability $|D|/p$. The uniform matrix lies in $H$ with probability $1/(p^2-1)$, giving $|D|/[p(p^2-1)]$ jointly. For the list $\{UT_d:d\in D\}$ chosen with $U$, pulling back sends every shifted candidate to $U^{-1}z+T_d$. Conditional on **each** $U$, $U^{-1}z$ is one uniform shared shift. The probability is $|D|/p$.

This construction concerns finite-plane unions and uniform invertible changes of their coordinates. For a fixed eligible digit sample $X\subseteq\{0,\ldots,7\}^r$ and a uniform linear map $L:\mathbb F_p^r\to V$, concentration under one shared shift for a list of order $p$ chosen after observing $L(X)$ remains open. [Digit projection and the shared-shift question](POISSON.md#simultaneous-concentration-for-a-list-of-translated-sidon-templates)

## Exact verification

The uniform concentration, deterministic choice and random-orientation probabilities above are paper proofs. The checker constructs the graphs, their unions and every affine image as finite point sets. Over $\mathbb F_3$ and $\mathbb F_5$ it verifies the two means by direct intersection for every curve and intercept function. It checks the single-intercept change bounds on every ternary curve and on $P$ and $\{(t^2,t)\}$ over $\mathbb F_5$. [Exact checker](check_affine_parabolas.py)

| $p$ | Preserving matrices / all invertible matrices | Affine parabolas | $\beta_p$ | $\alpha_p$ | Histogram on $\{(t^2,t)\}$ in order $0,\ldots,p$ |
|---:|---:|---:|---:|---:|---|
| 3 | 6 / 48 | 72 | $5/9$ | $19/27$ | $(0,5,14,8)$ |
| 5 | 20 / 480 | 600 | $369/625$ | $2101/3125$ | $(4,76,476,1154,1060,355)$ |

For $p=5$, $b(m)=m^2$ and $D=\{0,2\}$, exactly 200 of the 12,000 matrix/shift pairs give equality to a selected graph for the prescribed list, and 4,800 do so for the transformed list. The 355 full hits on the sideways parabola give examples of containment in a different translation class. The equivalence between deviation and selection uses (1) for sufficiently large primes. The checker verifies the two equality counts for every offset list on this union over $\mathbb F_5$ and on all 27 ternary unions.

Run these commands from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_affine_parabolas.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_parabola_patterns.py
./scripts/check.sh
~~~
