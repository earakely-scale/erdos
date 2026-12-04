# Poisson fibres for a random subset of a fixed host

Fix any set of $M$ real numbers and sample $N$ of them uniformly without replacement. If $N\to\infty$, $M/N\to\infty$ and $m/N\to c>0$, the phase-averaged fraction of occupied fibres converges in probability to $1-e^{-1/(2c)}$. The whole one-fibre distribution converges to Poisson. At $c=2/5$ the extraction gives a Sidon subset of size at least $(0.45125398-o(1))\sqrt N$ with high probability. The estimates below are uniform over the host.

These are paper proofs for task `t-be9273d68d`, with an exact Python check. The October 2026 sidon-palomar report and Park's independent November proof give the asymptotic coefficient $2/(3\sqrt3)$ for arbitrary real sets. The accepted occupancy experiments predicted the Poisson coefficient, and Conjecture G concerns the frequency of fibres of size at least three. Task `t-a8fbc2ca9a` asks for an improvement for **every** set in an energy range. That deterministic question remains open here. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338), [occupancy experiments](../beyond2/NOTES.md), [Conjecture G and the pair identity](../dichotomy/NOTES.md).

## Sampling and phases

Fix the host $D$ and an integer Freiman 2-model $u$ of the **whole host** before sampling. Such a model exists by choosing a rational linear functional on the rational span of $D$ that is injective on $D\cup(D+D)$, then clearing denominators. Only finitely many proper hyperplanes of functionals are excluded. On an integer host one can use the identity. Choose $A$ uniformly among the $N$-subsets of $D$. With this sample fixed, take independent uniform $\theta,\phi\in\mathbb T=\mathbb R/\mathbb Z$ and put

$$
 z_a=u(a)\theta+\phi,\qquad h=\frac1{2m},\qquad
 J_s=[s/m,s/m+h),\quad 0\le s<m .
$$

Write $X_s(A)=\#\{a\in A:z_a\in J_s\}$ and define, for $r\ge1$,

$$
 F_r(A;m)=\mathbb E_{\theta,\phi}\frac{\#\{s:X_s(A)\ge r\}}m
         =\Pr_{\theta,\phi}(X_0(A)\ge r).
$$

Translation of $\phi$ gives the second equality. This is the accepted compression with a common cyclic shift of its labels. In its original coordinates $x_a=mu(a)\theta+\eta$ with $\eta$ uniform in $[0,1)$, adding an independent uniform integer in $[0,m)$ to $\eta$ rotates the labels and makes the resulting shift divided by $m$ uniform on $\mathbb T$. [Dichotomy, Theorem B(i)](../dichotomy/NOTES.md).

One can also use the original real coordinates with a long-slope average. Write $a=v_a\cdot b$ for integer vectors $v_a$ and rationally independent real numbers $b_j$ by choosing and rescaling a rational basis. Take $z_a=v_a\cdot\Theta+\phi$ with $\Theta$ uniform on the corresponding torus. This is the limit of $z_a=at+\phi$ for $t$ uniform on $[0,T]$ as $T\to\infty$. Indeed, for each nonzero integer vector $k$, the average of $e^{2\pi i(k\cdot b)t}$ tends to zero. Trigonometric approximation gives Haar measure in the limit, and the finitely many bin boundaries have measure zero by the independent shift. The proof below applies to either phase law. The integer model gives an exact unit-interval slope average.

The scale matters for a bounded slope interval on raw real coordinates. For example, if $D\subset[0,h/2]$, every slope in $[0,1]$ puts the shifted images inside an arc of length at most $h/2$. Such an arc can meet at most one retained bin.

## A finite estimate

Let $1\le N\le M$, $m\ge1$, $\lambda=Nh$, and $Q_r(\lambda)=\Pr(\operatorname{Pois}(\lambda)\ge r)$. Put

$$
 B=Nh^2+\frac{N(N-1)}{M-1}h(1-h),
$$

with the second term zero for $M=1$.

**Theorem 1.** For every $r\ge1$, $|\mathbb E_A F_r(A;m)-Q_r(\lambda)|\le B$. For any finite nonempty set $R$ of positive integer thresholds and $t>0$,

$$
 \Pr_A\!\left(\max_{r\in R}|F_r(A;m)-Q_r(\lambda)|>B+t\right)
 \le 2|R|\exp\!\left(-\frac{2t^2}{Nh^2}\right).                 \tag{1}
$$

**Proof of the mean estimate.** Let $K=X_0(D)$ count the full host in one bin. For distinct $a,b$, $z_a$ is uniform independently of the slope, and $z_b-z_a$ is uniform since multiplication by a nonzero integer preserves uniform measure on the circle. For vector slopes use any nonzero coordinate of $v_b-v_a$. Thus $z_a,z_b$ are independent uniform points. The indicators of the bin have mean $h$ and are pairwise independent, giving

$$
 \mathbb E K=Mh,\qquad \operatorname{Var}K=Mh(1-h).
$$

Conditional on the phases, a uniform $N$-subset meets the $K$ marked points in a hypergeometric count. Let $G(k)$ be its probability of at least $r$ hits when $k$ of $M$ points are marked. Then $\mathbb E_A F_r=\mathbb E G(K)$. If $K_*\sim\operatorname{Bin}(M,h)$, obtained by marking the host points independently, the sampled points have independent Bernoulli marks. Hence $\mathbb E G(K_*)=\Pr(\operatorname{Bin}(N,h)\ge r)$.

When $M=1$ the two marking laws agree directly. For $M\ge2$ the second finite difference of $G$ satisfies

$$
 |G(k+2)-2G(k+1)+G(k)|\le L:=\frac{N(N-1)}{M(M-1)}
 \qquad(0\le k\le M-2).
$$

To see this, start with $k$ marked points and consider marking two more named points individually or together. Use the same random sample in all four evaluations. If $x$ old marks are sampled, the difference cancels unless both named points are sampled, an event of probability $L$. On that event its value is $f(x+2)-2f(x+1)+f(x)$ for $f(x)=\mathbf1_{x\ge r}$, of absolute value at most one.

Take $j=\lfloor Mh\rfloor$ and let $l$ be the line interpolating $G(j),G(j+1)$. At each integer $k\in[0,M]$,

$$
 |G(k)-l(k)|\le \frac L2(k-j)(k-j-1).
$$

Indeed the quadratic on the right plus or minus $G-l$ has nonnegative second differences and vanishes at the two adjacent integers $j,j+1$. The expectations of $l(K)$ and $l(K_*)$ agree. Both counts have mean $Mh$ and variance $Mh(1-h)$, so for either count the expected product on the right is $Mh(1-h)-\{Mh\}(1-\{Mh\})$. The triangle inequality gives

$$
 |\mathbb E G(K)-\mathbb E G(K_*)|\le L Mh(1-h).
$$

Finally the total variation distance between a Bernoulli$(h)$ and a Poisson$(h)$ variable is $h(1-e^{-h})\le h^2$ (the Bernoulli law has surplus mass only at 1). Coupling $N$ independent such pairs bounds the distance between the sums by $Nh^2$. This proves the stated $B$.

**Proof of concentration.** For an exchange of $a$ for $b$, let $C$ be the common part of the samples. The increment $F_r(C\cup\{a\};m)-F_r(C;m)$ is the probability that $X_0(C)=r-1$ and $z_a\in J_0$. Both possible increments lie in $[0,h]$, so the exchange changes $F_r$ by at most $h$.

Reveal the first $N$ entries of a uniform permutation of $D$. For any fixed prefix, two choices $a,b$ of the next point have their completions coupled by transposing $a,b$. The completed sets agree or differ by the single exchange. Thus the possible conditional means of $F_r$ at each reveal lie in an interval of length $h$. The centered Doob increment has conditional exponential moment at most $\exp(s^2h^2/8)$ at $s\in\mathbb R$. Indeed the log moment generating function has value and derivative zero at the origin and second derivative equal to a tilted variance, at most $h^2/4$ on such an interval. Iteration, the exponential Markov inequality and optimization in $s$ give the two-sided tail $2\exp(-2t^2/(Nh^2))$. Apply the mean estimate and sum over $R$ to obtain (1). ∎

For $m/N\to c>0$ the bias is $O_c(N^{-1}+N/M)$. Taking $R=\{1,3\}$ gives simultaneous error at most $B+h\sqrt{(N/2)\log(4/\delta)}$ from the two finite Poisson tails with probability at least $1-\delta$. Under $M/N\to\infty$, the limiting occupied fraction is $1-e^{-1/(2c)}$ and the fraction with three or more points tends to

$$
 1-e^{-1/(2c)}\left(1+\frac1{2c}+\frac1{8c^2}\right).
$$

Both limits are in probability over $A$. In fact the phase law of $X_0(A)$ conditional on $A$ converges in total variation in probability to $\operatorname{Pois}(1/(2c))$. Differences of successive tails give convergence on each finite set of counts. The remaining mass above $k$ is at most $\lambda/(k+1)$ for every $A$, since its phase mean is $Nh$. The limiting Poisson tail obeys the same Markov bound with mean $1/(2c)$.

**Corollary 2 (the window in Conjecture G).** With high probability a single sample satisfies $\mathbb E_{\theta,\phi}\#\{s:X_s(A)\ge3\}\ge N/64$ simultaneously for integers $5N/8\le m\le3N/4$. In the same phase model $J_0$ shrinks as $m$ increases. Thus $F_3(A;m)\ge F_3(A;\lfloor3N/4\rfloor)$ throughout the window. The latter converges in probability to $1-(17/9)e^{-2/3}>4/157$, since $e^{2/3}>\sum_{j=0}^3(2/3)^j/j!=157/81$. Multiplication by $m/N\ge5/8$ gives the result as $5/314>1/64$. ∎

## Sidon extraction

**Corollary 3.** Write $\ell(A)$ for the maximum size of a Sidon subset of the sample, with repeated summands allowed. For every fixed $c>0$ and $\varepsilon>0$, uniformly over the hosts above,

$$
 \Pr_A\!\left(\ell(A)\ge
 [\sqrt c(1-e^{-1/(2c)})-\varepsilon]\sqrt N\right)\longrightarrow1 .
$$

**Proof.** Take any cyclic Sidon set $S\subset\mathbb Z/m\mathbb Z$. In a uniform translate of $S$, keep one sample point from each occupied label. For retained $a$ write $mz_a=s_a+e_a$ using the representative $z_a\in[0,1)$, with $0\le e_a<1/2$. An equality of two input sums gives equality of the sums of $z_a$ modulo one. The difference of the two sums of errors is therefore an integer of absolute value less than one. It vanishes, giving equality of the label sums modulo $m$. The cyclic Sidon property recovers the unordered pair of labels, and the chosen representatives recover the inputs. Averaging this size over the phases and the independent translate shows $\ell(A)\ge |S|F_1(A;m)$ for each $A$. [Accepted extraction lemma](../NOTES.md).

By the prime number theorem one can take a prime $q\sim\sqrt{cN}$, since every interval $[x,(1+\eta)x]$ with fixed $\eta>0$ eventually contains a prime. Singer's set has $m=q^2+q+1$ and $|S|=q+1$. Thus $m/N\to c$ and $|S|/\sqrt N\to\sqrt c$. Apply Theorem 1 at $r=1$. Park's Ruzsa moduli $q(q-1)$ with $|S|=q-1$ give the same limit. [Bailleul–Riblet, Singer covering](https://arxiv.org/abs/2605.03181), [Park, occupancy of a cyclic Sidon set](https://doi.org/10.5281/zenodo.24528338). ∎

The finite estimate also applies to Park's affine map itself. Take a prime $P$ larger than all differences in absolute value in the integer model and larger than $2m$. The images $v u(a)+w\bmod P$ for uniform independent $v,w\in\mathbb F_P$ are pairwise independent by inversion of the two-point map. Park's windows $W_s=\{s+mj:0\le j<\lfloor P/(2m)\rfloor\}$ are translates of $W_0$. The proof of (1) therefore holds with $h=\lfloor P/(2m)\rfloor/P$. The window representatives lie below $P/2$, so equality of their two sums modulo $P$ lifts to an integer equality and hence to one of labels modulo $m$. Choosing $P/m\to\infty$ recovers Corollary 3. [Park, proof of the template lemma](https://doi.org/10.5281/zenodo.24528338).

At $c=2/5$ the coefficient is $\sqrt{2/5}(1-e^{-5/4})=0.4512539883\ldots$. It exceeds $9/20>2/(3\sqrt3)$, as $e^{5/4}>\sum_{j=0}^5(5/4)^j/j!>125/36$ and $(2/5)(89/125)^2>(9/20)^2>4/27$. The coefficient describes the random samples of each fixed host. The extremal quantity $\ell(N)$ takes a minimum over *all* $N$-sets. [Phal–Gemini, extremal formulation and upper bound](https://github.com/google-deepmind/formal-conjectures/pull/8984).

For a finite instance, take $N=10^6$, $M=10^9$, the prime $q=631$, $m=398793$, and $t=1/400$. With probability above $0.99$, the sample contains **at least 450 Sidon elements**, for every such host. In (1) even the joint failure probability for $R=\{1,3\}$ is below $4e^{-7}<0.01$. Using $e^\lambda>\sum_{j=0}^6\lambda^j/j!$ in the lower bound $632(Q_1(\lambda)-B-t)$ gives a value strictly above 449. The checker verifies both strict inequalities rationally.

## Low energy and the short-interval obstruction

**Proposition 4.** Let $E(A)$ count ordered solutions of $a+b=c+d$ in $A^4$. For every host,

$$
 \mathbb E_A E(A)\le 2N^2-N + N^4/M+2N^3/M .
$$

There are exactly $2N^2-N$ solutions from identical unordered pairs. A nontrivial solution with three distinct values has a doubled summand on one side, giving at most $2M^2$ ordered possibilities on the host. With four distinct values the first three entries determine the fourth, giving at most $M^3$ possibilities. Each prescribed set of $j$ distinct host points appears with probability at most $(N/M)^j$ by sampling without replacement. This proves the estimate. Markov gives

$$
 \Pr_A(E(A)\ge \varepsilon N^3)
   \le \varepsilon^{-1}(2/N+N/M+2/M).
$$

In particular $E(A)=o(N^3)$ with high probability in the sparse regime (take $\varepsilon$ equal to the square root of the parenthesis). ∎

Take $D=[1,M]\cap\mathbb Z$ in its given coordinates, with $N\ll M\ll N^2$ in the sense $N/M\to0$ and $M/N^2\to0$. For **every** $N$-subset, consider the event $0\le\theta<1/(4mM)$ and $s/m\le\phi<s/m+1/(4m)$ for some $s$. Its probability is $1/(16mM)$, and the entire set then lies in a single retained bin. For any fixed $j\ge2$ the raw Bonferroni sum through degree $2j$ of the occupied count consequently has phase expectation at most

$$
 N/2-\binom{N-1}{2j}/(16mM).
$$

Indeed at a bin of size $k\ge1$ that alternating sum equals $1-\binom{k-1}{2j}$, and it vanishes at $k=0$. The expected occupied count is at most the expected number of retained points, $N/2$. The bound is eventually negative already at degree four when $m\sim cN$. Specifying $s=0$ in the same event gives $\mathbb E_{\theta,\phi}\binom{X_0(A)}4\ge\binom N4/(16m^2M)$, which diverges as $N^2/M\to\infty$. Thus the fourth factorial moment can diverge while the one-bin law converges in total variation. For $M=\lfloor N^{3/2}\rfloor$, Proposition 4 also gives $\Pr(E(A)\ge N^{11/4})=O(N^{-1/4})$. Both occupancy conclusions of Theorem 1 hold on this short-interval family. [Dichotomy, Propositions E and E′](../dichotomy/NOTES.md).

## Reproduction

Run `python3 -B experiments/erdos530/lower-low-energy-random/check.py` from the repository root. The standard-library checker integrates small integer hosts and every fixed-size sample exactly, compares the sample tails to the hypergeometric mixture, checks the exchange and energy bounds, and verifies the constants above using rational arithmetic. It reuses the accepted phase quadratures. [Torus integral](../lower-small-doubling/verify.py), [circular-gap integral](../beyond2/triples.py).

For a full prime-field host the checker can also compute the sample-and-phase averages directly at larger sizes. A nonzero affine slope permutes the host, so the window contains exactly $\lfloor P/(2m)\rfloor$ candidates. A zero slope sends all points to a single uniform location. At $P=100003$, $N=300$, $m=120$, these two cases give mean fractions $0.71418708$ for occupied windows and $0.13046977$ for windows with at least three points (rounded).
