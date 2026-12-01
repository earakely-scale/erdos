# Autoconvolution bound for quasi-Sidon sets

**Theorem.** Let $C>0$ be any valid lower bound for Tao's constant $C_{1a}$. For any sequence of sets $A_N\subseteq\{1,\ldots,N\}$ with
$$
 E_N=\binom{|A_N|+1}{2}-|A_N+A_N|=o(|A_N|^2),
$$
one has
$$
 \limsup_{N\to\infty}\frac{|A_N|}{\sqrt N}\le \frac{2}{\sqrt C}.
$$
In particular, the published $C=1.28$ gives $1.767767\ldots$, below Pikhurko's $1.863949\ldots$.

## Finite inequality

Fix $N\ge1$, a nonempty set $A\subseteq[1,N]\cap\mathbb Z$, and an integer $H\ge1$. Write $k=|A|$ and $E=\binom{k+1}{2}-|A+A|$. Let $u_s$ count unordered pairs $a\le b$ with sum $s$, including the diagonal, and let $r_s$ count ordered pairs. Put $e_s=u_s-\mathbf 1_{A+A}(s)$. Then
$$
 e_s\ge0,\qquad \sum_s e_s=E,\qquad
 r_s\le 2u_s=2\mathbf 1_{A+A}(s)+2e_s.
$$
The last inequality counts each off-diagonal pair twice and each diagonal pair once.

Let $b_H(x)=H^{-1}\mathbf 1_{[0,H)}(x)$ and $g(x)=\sum_{a\in A} b_H(x-a)$. Each summand has integral one. Set $w_H=b_H*b_H$. The overlap of two intervals of length $H$ gives
$$
 w_H(x)=H^{-2}(H-|x-H|)_+,\qquad
 0\le w_H(x)\le H^{-1}.
$$
The shifts of $w_H$ over the integers sum to one. Indeed, for every real $z$ exactly $H$ integers $s$ satisfy $0\le z-s<H$, so $\sum_s b_H(z-s)=1$. Integrating this identity against $b_H$ gives $\sum_s w_H(x-s)=1$ for every $x$. This interchange involves only finitely many shifts for fixed $x$ and $y\in[0,H)$.

By expanding the finite sum in $g*g$,
$$
 (g*g)(x)=\sum_s r_s w_H(x-s)
 \le 2\sum_{s\in A+A}w_H(x-s)+2\sum_s e_s w_H(x-s)
 \le 2+\frac{2E}{H}.
$$
Thus a single sum can have many representations, and its excess enters only through the total $E$ divided by $H$.

The support of $g$ is contained in $[1,N+H]$, of length $L=N-1+H$. With $m=(1+N+H)/2$, define $f(t)=2L\,g(m+2Lt)$. Then $f$ is supported in $[-1/4,1/4]$ and $\int f=k$. Substitution $y=m+2Lu$ in $\int f(u)f(t-u)\,du$ gives $(f*f)(t)=2L\,(g*g)(2m+2Lt)$. These convolutions are continuous, since they are finite sums of translates of $w_H$ after rescaling. The defining inequality for $C_{1a}$ therefore gives
$$
 C k^2\le \|f*f\|_\infty\le 4(N-1+H)(1+E/H). \tag{1}
$$

## Asymptotics and constants

As $|A+A|\le 2N-1$, the identity $k(k+1)/2=|A+A|+E$ implies $k^2\le 8N$ whenever $E\le k^2/4$. This holds eventually along any sequence in the theorem, so $E=o(N)$. The formulation $|A+A|=(1+o(1))\binom{k}{2}$ also gives $E=o(k^2)$ if $k\to\infty$. Bounded $k$ gives $k/\sqrt N\to0$, and any subsequence with positive limiting coefficient has $k\to\infty$.

Take $M=\max(1,E)$ and $H=1+\lfloor\sqrt{NM}\rfloor$. Then $(H-1)/N\le\sqrt{M/N}$ and $E/H\le\sqrt{M/N}$. From inequality (1),
$$
 \frac{k}{\sqrt N}\le\frac{2}{\sqrt C}\left(1+\sqrt{\frac MN}\right).
$$
In the squared inequality the relative error is at most $2\sqrt{M/N}+M/N$. This controls both the enlargement of the support and the smoothed representation excess. Since $M=o(N)$, it proves the theorem.

| Input $C$ | Coefficient $2/\sqrt C$ |
| --- | ---: |
| $1.28=32/25$, Cloninger–Steinerberger | $5/(2\sqrt2)=1.767766953\ldots$ |
| $1.31=131/100$, Akhtyamov | $20/\sqrt{131}=1.747408113\ldots$ |
| $1.337=1337/1000$, Tomar preprint, Theorem 1.1 | $1.729674138\ldots$ |

The first two coefficients improve on Pikhurko's by about $0.09618$ and $0.11654$, respectively. The coefficient $2/\sqrt{C_{1a}}$ is the infimum furnished by inequality (1) as the lower-bound input $C$ ranges over valid choices. Under the task's stated ceiling $C_{1a}\le1.50266$, this infimum is at least $1.631547164\ldots$. The constants table reports a certificate value of about $1.502664613439360$, which rounds to $1.50266$ but is slightly larger. A conservative ceiling of $1.502665$ from that certificate puts the same limit at about $1.63154$. This limit concerns the bound $2/\sqrt C$. The argument leaves open refinements that use additional information about the representation profile.

## Exact checks

Run `python3 experiments/erdos840/check.py` from the repository root. It checks the baseline and excess contributions separately and verifies inequality (1) using exact integer and rational arithmetic. Each translated tent has integer knots and is affine between its knots, so the maximum over real inputs equals the maximum over integer inputs. At integer inputs its values multiplied by $H^2$ are the discrete convolution of two all-ones sequences of length $H$.

The script checks all 255 nonempty subsets of $[1,8]$ at four widths, as well as the two families below for $p=5,11,31,101$. It uses $B_p=\{1+2pi+(i^2\bmod p):0\le i<p\}$. Equal sums of two elements force equality of the sums of the indices because the residue part differs by less than $2p$. Reducing the two equalities modulo $p$ then gives the same sum and product of the indices in the field with $p$ elements, using that $p$ is odd. The unordered index pairs coincide because they are the roots of the same monic quadratic. Thus $B_p$ is Sidon.

With $D=\max B_p$, the reflected family is $B_p\cup (3D+1-B_p)$ in $[1,3D]$. Sums of two points from $B_p$, mixed sums, and sums of two reflected points lie in $[2,2D]$, $[2D+2,4D]$, and $[4D+2,6D]$, respectively. Within the outer ranges, sums are distinct by the Sidon property. Mixed sums correspond to differences in $B_p$, whose nonzero ordered differences are distinct by the Sidon property. The zero difference occurs $p$ times, all at the same mixed sum, so $E=p-1=o((2p)^2)$. At that sum there are $2p$ ordered representations.

| Family, $p=101$ | $N$ | $k$ | $E$ | Raw ordered peak | $H$ | Peak of $g*g$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Sidon | 20202 | 101 | 0 | 2 | 143 | $11486/20449$ |
| Reflected | 60606 | 202 | 100 | 202 | 2462 | $1456126/1515361$ |

## Literature check

Pikhurko's published Theorem 3 supplies the comparison bound. The indexed problem statement and discussion still list the problem as open and cite that bound. Searches for “quasi-Sidon” with “autoconvolution” and for improvements to Pikhurko's bound did not locate a primary source giving the transfer in inequality (1) for quasi-Sidon sets. The autoconvolution literature does explicitly treat generalized Sidon sets with a pointwise multiplicity bound, including Corollary 1.2 in Tomar's preprint. Here the hypothesis controls only total excess. This is an internal proof draft for mathematical review.

- [Erdős Problem 840](https://www.erdosproblems.com/latex/840) and [discussion](https://www.erdosproblems.com/forum/thread/840)
- [Pikhurko, *Dense Edge-Magic Graphs and Thin Additive Bases*, Theorem 3](https://pikhurko.github.io/E/Pikhurko06dm.pdf)
- [Cloninger and Steinerberger, *On Suprema of Autoconvolutions with an Application to Sidon Sets*](https://arxiv.org/abs/1403.7988)
- [Tao's constants table, entry 1a, including Akhtyamov's formalization and the upper witnesses](https://teorth.github.io/optimizationproblems/constants/1a.html)
- [Tomar, *Certified lower bounds for the first and the signed third autocorrelation constants*, Theorem 1.1](https://hexagonmath.org/pdf/2611.00395v1)
