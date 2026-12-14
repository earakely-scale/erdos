# A counterexample to the per-triple condition for Erdős #530

There are $n$-point integer sets of additive energy $\Theta(n^{11/4})$ on which triples with bounded conditional excess carry vanishing hit probability in total. This disproves the condition proposed in lower-fourth, even after restriction to any fixed positive fraction of the set in its given coordinates. On the separated rows where the condition holds, its sharp conditional-mean estimate gives Sidon coefficient $59\sqrt3/243=0.42053908\ldots$ at the classical load, or $0.44386616\ldots$ after optimizing the load. A uniform gain over $c_0=2/(3\sqrt3)$ remains open. The results below are paper proofs with exact finite checks. [Original condition and separated rows](../lower-fourth/NOTES.md) · [Checker](check.py)

## The gain from a bounded conditional mean

Let $\theta,t$ be independent uniform circle variables. Fix an arc of length $h$ and write $H$ for the set of $a\in A\subset\mathbb Z$ with $a\theta+t$ in the arc, $R=|H|$, and $n=|A|$. For an unordered triple $\tau\subset A$, put

$$
P_\tau=\Pr(\tau\subset H),\qquad
D_\tau=\mathbb E[(R-3)\mathbf1_{\tau\subset H}],\qquad
C_\tau=D_\tau/P_\tau .
$$

The proposed condition asks whether, for each fixed $\eta>0$, some $c,C>0$ give at least $cn^3$ triples with $C_\tau\le C$ on every sufficiently large input of ordered additive energy $E(A)\le\eta n^3$. The width is $h=1/(2m)$ at a Singer modulus $m\sim3n/4$, so $nh\to\lambda=2/3$. A size-$b$ Singer template gives a Sidon subset of expected size $b\Pr(R>0)$, with $b/\sqrt n\to\sqrt3/2$. Put $G(0)=0$ and $G(r)=3\binom r3/r$ for $r\ge1$. Pairwise independence gives

$$
\Pr(R>0)=nh-\binom n2h^2+\mathbb E G(R).
$$

The first two terms tend to $4/9$. [Affine extraction and triple probabilities](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability)

**Proposition 1.** Suppose the triples with $C_\tau\le C$ have total hit mass at least $\tau_0$. Write $j=3+\lfloor C\rfloor$, $u=C-\lfloor C\rfloor$, and define

$$
w(C)=3\left(\frac{1-u}{j}+\frac{u}{j+1}\right).
$$

Then $\mathbb E G(R)\ge\tau_0 w(C)$. The resulting asymptotic coefficient is at least

$$
c_0+\frac{\sqrt3}{2}\,\tau_0 w(C)
$$

when $\tau_0$ bounds the limiting mass from below. For the count formulation one may take $\tau_0=(25/27)c(2/3)^3$, since $P_\tau\ge(25/27)h^3$ for every triple. [Triple probability bound (3)](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability)

*Proof.* Each cell of size $r\ge3$ contributes $3/r$ once per triple it contains. Hence

$$
\mathbb E G(R)=\sum_\tau P_\tau\,\mathbb E[3/R\mid\tau\subset H].
$$

On the integers $r\ge3$, the line through $(j,3/j)$ and $(j+1,3/(j+1))$ lies below $3/r$. The difference is $3(r-j)(r-j-1)/(rj(j+1))$. The line is decreasing, so its conditional expectation is at least $w(C)$ when the conditional mean of $R$ is at most $3+C$. Summing proves the bound. This applies the discrete convexity argument for cell moments to each triple separately. [Four-moment interpolation](../lower-fixed-moments/NOTES.md)

The multiplier is optimal given the mass and conditional-mean data alone. On $n\ge j+1$ labelled sites choose a uniform subset of size $r=j$ or $j+1$, with size probabilities proportional to $(1-u)/\binom j3$ and $u/\binom{j+1}3$. Conditioning on a particular triple hitting multiplies these weights by $\binom r3/\binom n3$. Every triple has $C_\tau=C$ and attains equality. Mixing in an empty cell scales the triple mass and the surplus together.

For the separated rows, triples in three distinct rows have mass tending to $\lambda^3/6=4/81$ and $C_\tau\le2/3+o(1)$ uniformly. Thus $w(2/3)=5/6$, the surplus is at least $10/243-o(1)$, and the gain over $c_0$ is $5\sqrt3/243-o(1)$. Sharpness at these limiting data persists with the first two moments fixed. Give $R=0,1,2,3,4$ respective masses $(125,82,30,4,2)/243$ and choose a uniform $R$-subset. This gives $\mathbb E R=2/3$, $\mathbb E\binom R2=2/9$, and equality in the surplus bound. The actual separated-row occupation gives the larger coefficient $(\sqrt3/2)(1-e^{-2/3})=0.42139313\ldots$. [Separated-row mass and Poisson law](../lower-fourth/NOTES.md#2-what-survives-a-per-triple-condition)

**Optimizing the load on the separated rows.** At any fixed $nh\to\lambda>0$, the same row coupling gives mass $\lambda^3/6+o(1)$ on triples from three distinct rows and $C_\tau\le\lambda+o(1)$ there. Take a Singer modulus $m\sim n/(2\lambda)$, so $b/\sqrt n\to1/\sqrt{2\lambda}$. The resulting coefficient is

$$
f(\lambda)=\frac{\lambda-\lambda^2/2+(\lambda^3/6)w(\lambda)}{\sqrt{2\lambda}}.
$$

Its maximum lies in $(0.44386616,0.44386617)$, at the unique root in $(1,2)$ of $40-60\lambda+30\lambda^2-7\lambda^3=0$. Indeed, with $s=\lfloor\lambda\rfloor$ and $d=(s+3)(s+4)$, the sign of $f'$ in the interior of each interval is the sign of $2d-3d\lambda+5(2s+4)\lambda^2-7\lambda^3$. For $s=0,1,2$ these cubics decrease strictly, since their derivatives have negative leading coefficient and negative discriminant. Their endpoint values on the corresponding unit intervals are $(24,1),(3,-16),(-16,-39)$, respectively. For $\lambda\ge3$ even full occupation gives at most $1/\sqrt6<f(1)$. [Separated-row estimates at fixed load](../lower-fourth/NOTES.md#2-what-survives-a-per-triple-condition) · [Choice of Singer moduli](../lower-beyond/NOTES.md#the-sharp-finite-occupation-bound-from-three-moments)

## Sparse subsets of a short interval

**Theorem 2.** Set $n=k^4$, $M=k^5$ for integers $k\ge2$. There are sets $A_k\subset\{0,\ldots,M-1\}$ of size $n$ and energy $\Theta(n^{11/4})$ such that, for every fixed $C\ge0$ and every sequence of widths with $nh\to\lambda\in(0,\infty)$,

$$
\sum_{\tau:\,C_\tau\le C}P_\tau=o(1),\qquad
\#\{\tau:C_\tau\le C\}=o(n^3),\qquad
\sum_\tau P_\tau w(C_\tau)=o(1).
$$

The same conclusions hold on every $B_k\subseteq A_k$ with $|B_k|\ge\alpha n$ for fixed $\alpha>0$, using $|B_k|h\to\lambda$.

*The common event.* Write $q_\tau=(c-a)/\gcd(b-a,c-a)$ for the primitive span of $a<b<c$, and $U(A)=\sum_\tau 1/q_\tau$. For $|\theta|\le h/(M-1)$, a set of shifts of measure at least $h-(M-1)|\theta|$ puts the entire ambient interval in the cell. Integrating gives probability at least $h^2/(M-1)$ for $h\le1/2$. This event contributes $n-3$ extra points to every triple. From the affine triple estimate we also have $|P_\tau-h^3|\le h^2/q_\tau$. [Triple formula (2)](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability)

It follows that

$$
\begin{aligned}
  P_\tau\le 2h^3 &\ \Longrightarrow\
      C_\tau\ge L:=\frac{n-3}{2h(M-1)},\\
  \sum_{P_\tau>2h^3}P_\tau &\le 2h^2U(A),\\
  \left|\sum_\tau P_\tau-\binom n3h^3\right| &\le h^2U(A).
\end{aligned}
$$

For the second inequality each exceptional $P_\tau$ is at most $h^3+h^2/q_\tau$ and hence at most $2h^2/q_\tau$.

*An explicit counterexample to the count condition.* In fact, every $n$-subset of an interval of length $M=o(n^{3/2})$ has only $O_C(M^2)=o(n^3)$ triples with $C_\tau\le C$ at fixed load. For $C>0$, the common event forces

$$
\frac1{q_\tau}\ge\frac{n-3}{C(M-1)}-h
$$

on every such triple, so $q_\tau=O_C(M/n)$. For fixed endpoints $a<c$, the reduced fraction $(b-a)/(c-a)$ determines $b$. At most $\sum_{q\le Q}(q-1)\le Q^2/2$ middle points have denominator at most $Q$. Summing over endpoint pairs proves the count. For $C=0$ the common event excludes every triple once $n>3$.

Take all $n=4^t$ base-seven integers with $t$ digits in $\{0,1,2,3\}$, allowing leading zeros. They lie in an interval of length $7^t=o(n^{3/2})$. Pair sums have no carries, so the energy is exactly $(1^2+2^2+3^2+4^2+3^2+2^2+1^2)^t=44^t$. It exceeds $n^{5/2}=32^t$ by a diverging factor and is $o(n^3)$ since $n^3=64^t$. At $t=100$ and $h\le1/n$, the denominator count bounds the fraction of triples with $C_\tau\le10$ by $4\cdot10^{-10}$. This deterministic family answers the question in lower-fourth §3. The next construction controls the total probability carried by the exceptional triples as well.

*Choosing the sets.* Put $d_M=\lceil\log_2 M\rceil$. At least half of all $n$-subsets of the interval satisfy both

$$
U(A)\le 4n^3d_M/M,\qquad E(A)\le4(6n^2+n^4/M). \tag{1}
$$

Indeed, a triple of primitive span $q$ has the form $a,a+ju,a+jq$ with $1\le u<q$, $\gcd(u,q)=1$. There are at most $M$ choices of $a$, $M/q$ choices of $j$, and $q$ choices of $u$. Thus the reciprocal spans over the whole interval sum to at most $M^2\sum_{q=2}^{M-1}1/q\le M^2 d_M$. Sampling without replacement retains any specified $r$ distinct sites with probability at most $(n/M)^r$. Taking $r=3$ bounds $\mathbb E_A U(A)$ by $n^3d_M/M$.

For $E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}$, at most $6n^2$ solutions have a repeated entry. Choose the two equal positions, their value and one other entry, which determines the fourth. The interval has at most $M^3$ solutions with four distinct entries. Taking $r=4$ bounds $\mathbb E_A E(A)$ by $6n^2+n^4/M$. Markov's inequality and a union bound give (1). For a fully specified sequence one can take the lexicographically first set satisfying (1) at each $k$. Cauchy–Schwarz on at most $2M-1$ pair sums gives $E(A)\ge n^4/(2M-1)$. Together these estimates put the energy between constant multiples of $k^{11}=n^{11/4}$.

*Consequences.* Take any $\Lambda>\lambda$. Eventually $nh\le\Lambda$ and $L\ge k^3/(4\Lambda)$. The exceptional hit mass is at most $8\Lambda^2 d_M/k=o(1)$. All triples with $C_\tau\le C$ are eventually exceptional, and their number is $o(n^3)$ by $P_\tau\ge(25/27)h^3$. The total triple mass tends to $\lambda^3/6$. Since $w\le1$ is decreasing to zero,

$$
\sum_\tau P_\tau w(C_\tau)
\le 2h^2 U(A)+w(L)\sum_\tau P_\tau\ \longrightarrow\ 0 .
$$

For example, at $k=2^{20}$ and $h\le1/n$, all but at most $25/32768$ of the absolute hit mass has $C_\tau\ge2^{58}$. For a restriction of size $n'\ge\alpha n$, use $U(B_k)\le U(A_k)$, the same ambient interval, and $n'h\le\Lambda$ eventually. Its exceptional mass is at most $8\Lambda^2d_M/(\alpha^2 k)$ and $L\ge\alpha^2 k^3/(4\Lambda)$ for large $k$. The energy bounds persist since $E(B_k)\le E(A_k)$ and $E(B_k)\ge(n')^4/(2M-1)$. These examples also have few pairs at low-multiplicity gaps. At most $M-1$ positive gaps of multiplicity at most $K\sqrt n$ account for at most $KM\sqrt n=o(n^2)$ pairs for fixed $K$. [Middle-energy and popular-gap tests](../lower-synthesis/NOTES.md#a-theorem-with-a-uniform-margin)

On the full examples, optimizing the half-width Singer modulus still gives exactly $c_0$ as the leading coefficient of the certificate $b(nh-\binom n2h^2+\sum_\tau P_\tau w(C_\tau))$. At fixed limiting load $\lambda>0$ its normalized value tends to $(\lambda-\lambda^2/2)/\sqrt{2\lambda}$, maximized at $\lambda=2/3$. Along loads tending to zero or infinity, use $\Pr(R>0)\le\min(nh,1)$ and $b\le1+\sqrt m$ to bound the normalized certificate from above by $o(1)$. Subsequence extraction covers arbitrary choices of modulus. [Classical modulus and two-moment coefficient](../lower-beyond/NOTES.md#the-sharp-finite-occupation-bound-from-three-moments)

**Changing integer models.** One can also make the obstruction persist in every injective, pair-sum-preserving integer model of the full input. Adjoin $G=\{0,\ldots,s\}\cup\{0,s,\ldots,s^2\}$ to $A_k$, with $s=\lceil\sqrt M\rceil$ and $V=s^2+1$. Its $O(\sqrt M)=o(n)$ sites add at most $4|G|(n+|G|)^2=o(n^{11/4})$ energy solutions, by choosing a planted position and two other entries. A fixed planted site belongs to at most $3V$ triples of any given primitive span $q$ in the ambient interval. Choose its position among the three sites, the step $j\le V/q$ and the numerator $u<q$. Hence the increase in $U$ is at most $3|G|V d_V=O(M^{3/2}\log M)=o(n^2)$. All estimates for the vanishing mass still apply. The consecutive sites and the multiples of $s$ force a sum-preserving map to have the form $x\mapsto ax+b$ first on $G$, then at each $x=s\lfloor x/s\rfloor+(x\bmod s)$ by comparing its sum with zero. For an injective integer model $a$ is a nonzero integer, so $(a\theta,t+b\theta)$ is again uniform on the two-torus. [Accepted proof of the affine constraint, Proposition 2](../lower-hunt/NOTES.md#a-rectangle-that-defeats-prescribed-scalar-cyclic-lifts)

## What the same cell actually sees

**Proposition 3.** The sets satisfying (1) can also be chosen so that, at the classical widths, $\Pr(R=3)\to e^{-2/3}(2/3)^3/6$ and $\Pr(R>0)\to1-e^{-2/3}$. Thus even the triples hitting cells of size exactly three give a positive surplus on these counterexamples. The Sidon lower bound itself remains open above $c_0$ for general inputs.

*Proof.* For a uniform $n$-subset $A$ and a random affine cell, first expose the cell. Its number $X$ of ambient sites has mean $Mh$ and variance $Mh(1-h)$ by pairwise independence. Hence $X/(M/n)\to\lambda$ in probability. Conditional on those sites, $R$ is hypergeometric. On $X=(\lambda+o(1))M/n$, its probability of zero is

$$
p_0=\prod_{i=0}^{n-1}\left(1-\frac{X}{M-i}\right)\longrightarrow e^{-\lambda}.
$$

Indeed the subtracted terms have sum $\lambda+o(1)$ and maximum $O(1/n)$. For fixed $r$, the ratio $p_r/p_0$ equals $\binom Xr\prod_{i=0}^{r-1}(n-i)/(M-X-n+1+i)$ and tends to $\lambda^r/r!$. Boundedness gives the same limits after averaging the probabilities over cells.

For fixed $A$ write $f_r(A)=\Pr_{\theta,t}(R=r)$. Swapping one selected site for another changes $f_r$ by at most $2h$, the chance that either hits. Expose the uniform sample one site at a time. Completions from two different next sites can be paired by transposing those two labels, so the conditional means differ by at most $2h$. The martingale of conditional means thus has variance at most $4nh^2=o(1)$ by orthogonality of its increments. Both $f_0$ and $f_3$ converge in probability over $A$ to the displayed Poisson masses. Since (1) holds with probability at least $1/2$, a sequence satisfying all three conclusions exists. Direct modular sections also give a Sidon gain for typical sparse interval samples. [Sparse interval sections](../lower-synthesis/NOTES.md#classes-with-proved-gains)

## Reproduction and sources

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-triple/check.py
~~~

The checker uses rational arithmetic, the accepted affine integrator and the triple formula. It verifies the sharp multiplier and its constants, the common-event and exceptional-mass estimates on actual integer inputs, the sampling bounds by exhaustive enumeration, and the hypergeometric mixture against integrated cell laws. The asymptotic existence and concentration arguments are proved above.

The earliest proof of $c_0$ in the available papers is the October 2026 sidon-palomar report. Park proved it independently. Bailleul and Riblet gave the earlier $1/(3\sqrt3)$ coefficient, and Phal and Gemini proved an upper coefficient below one. The literature check used these four offline sources. [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
