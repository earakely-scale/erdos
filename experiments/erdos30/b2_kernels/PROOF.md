# Two symmetric factors of the Erdős #30 ramp

Alternating the roots of a discrete ramp gives two symmetric rows. We
identify their continuum limit by an infinite product and prove that its
renewal profiles give exact covering and \(ab=8/9\) in the signed setting.
Akwei's fixed-\(K\) question for nonnegative kernels still requires a sign
proof. Nonnegativity and covering are verified in exact arithmetic for
eight finite witnesses through width 1023.

## 1. Continuum covering and energy

Use the descending ramp \(h(x)=2(1-x)\mathbf1_{[0,1]}(x)\), with the same
autocorrelation as the ascending ramp. Write \(\widetilde f(x)=f(-x)\) and
\(A_f=f*\widetilde f\). Direct integration gives
\(A_h(t)=4/3-2|t|+2|t|^3/3\) for \(|t|\le1\), and zero outside.
Suppose \(\rho_k\) are real symmetric unit-mass \(L^2\) functions supported
on \([0,1]\), with probability weights \(\lambda_k\), and
\[
             \sum_k\lambda_k A_{\rho_k}=A_h. \tag{1}
\]
This section allows signed \(\rho_k\).

Let \(Q\) be uniform on \([0,1]\), \(H=\mathbf1_{[0,\infty)}\), and
\(U=\sum_{j\ge0} Q^{*j}=\delta_0+r(t)\,dt\) its renewal measure.
Define \(\mu=U/2\) and \(\omega_k=\mu*\rho_k\). Since \(h/2=H-Q*H\),
the renewal series telescopes to \(\mu*h=H\). The remainder after
\(j\) terms is the probability that the sum of \(j\) independent uniform
jumps is at most \(t\), which tends to zero at each fixed \(t\).
Consequently, for every \(u\ge0\),
\[
 \begin{aligned}
 \sum_k\lambda_k\int_0^1 \rho_k(x)\omega_k(u+x)\,dx
     &=\left(\mu*\sum_k\lambda_k A_{\rho_k}\right)(u)\\
     &=(\mu*A_h)(u)=\int_0^1 h(x)H(u+x)\,dx=1 .
 \end{aligned} \tag{2}
\]
The iterated integrals are absolutely integrable for each \(u\) by
Cauchy–Schwarz and local finiteness of \(\mu\).

In fact \(r(t)=2+O(e^{-ct})\) for some \(c>0\). To see this, the renewal
density is \(e^t\) for \(0<t<1\) and satisfies
\(r(t)=\int_{t-1}^t r(s)\,ds\) for \(t>1\). It lies between \(1\) and \(e\)
almost everywhere. On each new unit interval the positive excess over
\(e\) is bounded by its integral since the start of that interval, so it
vanishes by Grönwall's inequality. The deficit below \(1\) obeys the same
estimate. Use the time until the next renewal as a Markov state in
\([0,1]\). From any initial residual \(x\), the residual at time \(2\) has
density at least \(1/4\) on \((0,1/4)\). Indeed, restrict the last renewal
before time \(2\) to \(s\in(3/2,7/4)\). Its density is \(r(s-x)\ge1\),
and the jump to \(2+y\) has density one for \(0<y<1/4\).
A jump straddling \(2\) identifies the last renewal uniquely. This
minorization makes the transition over two time units a strict contraction
on probability measures in total variation. It has a stationary law which
is approached exponentially, uniformly in the initial state.
For \(t>2\), the renewal density at time \(t\) is the expectation of
\(r(2-x)\) over the residual state at time \(t-2\). The test function is
bounded, so \(r(t)\) converges exponentially to a constant. From
\(\mu*h=H\) and \(\int h=1\), this constant is \(2\).
Thus \(\omega_k-1\in L^1\cap L^2\) on the half-line.
If the factors are nonnegative, the profiles are also nonnegative.

At \(t=0\), equation (1) gives \(a=4/3\). To evaluate \(b\), truncate
the measure to \(\mu_T=\mu|_{[0,T]}\). For any real factor \(f\),
\[
        \|\mu_T*f\|_2^2=\iint A_f(x-y)\,d\mu_T(x)d\mu_T(y).
\]
The weighted sum of these energies for \(\rho_k\) equals the one for \(h\)
by (1). On \([0,T]\) the truncated convolutions agree with the
untruncated profiles. The truncated convolution at \(T+s\), \(0<s<1\),
converges uniformly to \(S_f(s)=\int_s^1 f(x)\,dx\) as the density of
\(\mu\) tends to one. It vanishes beyond \(T+1\).
Comparing the energies and letting \(T\) tend to infinity yields
\[
 \sum_k\lambda_k\int_0^\infty(\omega_k^2-1)
       =\int_0^1 S_h^2-\sum_k\lambda_k\int_0^1 S_{\rho_k}^2 .
\]
For any real unit-mass \(f\) on \([0,1]\), Fubini and
\(2\min(x,y)=x+y-|x-y|\) give
\[
 \int_0^1 S_f(s)^2\,ds=\int_0^1 x f(x)\,dx
                    -\frac12\int_{\mathbb R}|t|A_f(t)\,dt .
\]
The autocorrelation terms cancel by (1). The ramp has mean \(1/3\) and
each symmetric factor has mean \(1/2\), so the difference is \(-1/6\).
Therefore \(b=2/3\) and \(ab=8/9\).

## 2. Alternating factors and their continuum limit

For odd \(m\ge3\), let \(P_m(z)=\sum_{j=0}^{m-1}(j+1)z^j\).
The roots are inside the unit disk, since in
\((1-z)P_m(z)=\sum_{j=0}^{m-1}z^j-m z^m\) the last term dominates
for \(|z|>1\) and the triangle inequality is strict on \(|z|=1,\ z\ne1\).
The numerator \((1-z)^2P_m(z)=1-(m+1)z^m+mz^{m+1}\) is positive on
the negative real axis when \(m\) is odd, and its derivative shows that
the roots of \(P_m\) are simple. The positive coefficients rule out
nonnegative real roots.

Write the upper-half-plane roots in increasing argument as \(r_{m,k}\),
\(1\le k\le(m-1)/2\). Then
\[
      \frac{2\pi k}{m}<\arg r_{m,k}<\frac{2\pi k+\pi/2}{m}. \tag{3}
\]
For a proof, write \(r=q e^{i\theta}\), \(0<\theta\le\pi\).
The modulus \(q^m|m+1-mq e^{i\theta}|\) strictly increases from zero to
a value greater than one on \(0\le q\le1\). Logarithmic differentiation
uses \(|m+1-mq e^{i\theta}|>q\) for \(q<1\). Along the level set of
modulus one, the imaginary part of \(F(\log r)\), where
\(F(w)=mw+\log(m+1-m e^w)\), increases strictly from \(0\) to \(m\pi\).
The endpoints follow from the modulus equation. In the coordinate
\(\log r\), radial monotonicity gives \(\operatorname{Re}F'>0\), so
the Cauchy–Riemann equations give phase derivative
\(|F'|^2/\operatorname{Re}F'\) along the level set.
The second logarithm in \(F\) has argument between \(-\pi/2\) and zero
for \(0<\theta<\pi\). The roots occur exactly where the phase is
\(2\pi k\), which proves (3).

Take \(v_{m,k}=r_{m,k}\) for odd \(k\) and
\(v_{m,k}=\overline{r_{m,k}}\) for even \(k\). The polynomial
\[
   G_m(z)=c_m\prod_{k=1}^{(m-1)/2}
           \left(1-(v_{m,k}+v_{m,k}^{-1})z+z^2\right)
\]
is palindromic. Choose \(c_m>0\) such that \(|G_m(1)|=1\).
The roots of \(G_m\overline{G_m}\), where the bar conjugates coefficients,
are the ramp roots and their reciprocals. Equality at \(z=1\) fixes
the multiplicative constant. Its real and imaginary coefficient rows
\(f_{m,1}\) and \(f_{m,2}\) therefore satisfy
\[
 A_{f_{m,1}}+A_{f_{m,2}}=A_{p_m},\qquad
 p_m(j)=\frac{2(m-j)}{m(m+1)}\quad(0\le j<m). \tag{4}
\]
Here autocorrelations are on the integer lattice. The coefficient square
of a palindromic polynomial is its row autocorrelation shifted by \(m-1\).
Dividing each row by its mass and weighting by its mass squared converts
(4) to the lattice version of (1) when the masses are nonzero.

For the continuum formula define \(s_k=a_k+i b_k\) by \(e^{s_k}=1+s_k\),
where \(a_k>0\) and \(2\pi k<b_k<2\pi k+\pi/2\). For fixed \(b>0\) the
modulus equation \(e^{2a}=(1+a)^2+b^2\) determines a unique
\(a=a(b)>0\), increasing in \(b\). The phase function
\(b-\arctan(b/(1+a(b)))\) strictly increases from zero to infinity.
Indeed, the derivative of the arctangent is at most
\((1+a)/((1+a)^2+b^2)<1\). This proves uniqueness of each \(s_k\).
Set
\[
 \begin{aligned}
 \zeta_k &=
   \begin{cases}
       b_k+i a_k & k\text{ odd},\\
       b_k-i a_k & k\text{ even},
   \end{cases}\\
 \vartheta&=\sum_{k\ge1}(-1)^{k+1}2\arctan(a_k/b_k),\\
 \mathcal G(z)&=e^{i\vartheta}\prod_{k\ge1}(1-z^2/\zeta_k^2).
 \end{aligned} \tag{5}
\]
For \(b\ge2\pi\), we have \(a\ge\log b>1\) and
\(ba'(b)=b^2/(a+a^2+b^2)<1\). Thus \(a(b)/b\) strictly decreases.
Also \(a(b)<b\) in this range since \(e^{2b}>(1+b)^2+b^2\).
The alternating series for \(\vartheta\) therefore converges and lies
strictly between zero and \(\pi/2\).

For the transform convention \(\widehat f(z)=\int e^{izx}f(x)\,dx\),
let \(g\) be the inverse Fourier transform of \(\mathcal G\).
We show below that \(g\) is even, belongs to \(L^2\), and is supported
on \([-1/2,1/2]\). The continuum pair and weights are
\[
 \rho_1(x)=\frac{\operatorname{Re}g(x-1/2)}{\cos\vartheta},
 \qquad \rho_2(x)=\frac{\operatorname{Im}g(x-1/2)}{\sin\vartheta},
 \qquad (\lambda_1,\lambda_2)=(\cos^2\vartheta,\sin^2\vartheta).
 \tag{6}
\]
The boundary profiles are \(\omega_k=\mu*\rho_k\) from Section 1.
They can be evaluated using
\[
 \omega_k(t)=\frac12\rho_k(t)
      +\frac12\int_0^{\min(t,1)}r(t-x)\rho_k(x)\,dx,\qquad
 r(t)=e^t+\sum_{1\le j<t}(-1)^j e^{t-j}
       \left(\frac{(t-j)^{j-1}}{(j-1)!}+\frac{(t-j)^j}{j!}\right)
\]
for almost every \(t>0\). The finite sum follows by expanding the
Laplace transform of \(U\) as
\(s/(s-1+e^{-s})=\sum_{j\ge0}(-1)^j e^{-js}s/(s-1)^{j+1}\)
in a right half-plane and inverting each delayed term.

Embed the complex coefficients of \(G_m\) as heights \(m\) times the
coefficients on the \(m\) equal cells of \([-1/2,1/2]\). The transform of
this step function is \(\operatorname{sinc}(z/(2m))\) times
\(e^{-iz(m-1)/(2m)}G_m(e^{iz/m})\), where \(\operatorname{sinc}(x)=\sin(x)/x\)
with the continuous value at zero. Dividing the centered polynomial
by \(G_m(1)\) gives a product with factors
\[
        1+\frac{2\cos(z/m)-2}{2-v_{m,k}-v_{m,k}^{-1}} .
\]
For fixed \(k\), \(m\log r_{m,k}\to-\overline{s_k}\). Indeed,
\(1-e^w(m+1-m e^{w/m})\) converges locally uniformly to \(1-e^w(1-w)\).
Hurwitz's theorem gives a zero near the simple zero \(-\overline{s_k}\),
indexed by (3). The denominator of each factor has absolute value
\(|1-v_{m,k}|^2/|v_{m,k}|\ge2-2\cos(\arg r_{m,k})\).
On a fixed compact set of \(z\) the factor thus differs from one by
\(O(k^{-2})\), uniformly in \(m\). This proves local uniform convergence
to the product in (5).

For the phase, write \(r=q e^{i\theta}\) with \(A=-\log q\) along the
modulus-one curve from (3). The argument of \(2-r-r^{-1}\) is
\[
     \phi_m(\theta)=2\arctan\bigl(\cot(\theta/2)\tanh(A/2)\bigr).
\]
Thus \(G_m(1)=\exp(i\sum_k(-1)^{k+1}\phi_m(\arg r_{m,k}))\).
Each fixed-index phase tends to \(2\arctan(a_k/b_k)\).
The defining modulus equation gives
\[
 mA\le\log(1+mA+m\theta),\qquad
 0\le A'(\theta)=
 \frac{q\sin\theta}{m+1+m q^2-(2m+1)q\cos\theta}
 \le\frac{\cot(\theta/2)}{2m+1}.
\]
The first inequality uses \(|1-r|\le A+\theta\), and implies
\(mA=O(1+\log(1+m\theta))\). For the derivative, differentiate the modulus
equation and write the denominator as
\((1-q)(m+1-mq)+(2m+1)q(1-\cos\theta)\).
On \([\theta_K,\pi]\), where \(\theta_K=\arg r_{m,K}\), the positive
variation of \(\phi_m\) is bounded by
\(\int_{\theta_K}^\pi\cot^2(\theta/2)/(2m+1)\,d\theta=O(1/K)\).
The total variation is at most twice the positive variation plus
\(\phi_m(\theta_K)=O((1+\log K)/K)\).
Pairing successive terms gives the uniform alternating tail bound
\(O((1+\log K)/K)\) and hence convergence of \(G_m(1)\) to \(e^{i\vartheta}\).

The step functions have squared \(L^2\) norm \(m A_{p_m}(0)\to4/3\) by
(4). Weak compactness in \(L^2([-1/2,1/2])\) gives subsequential limits.
The transform convergence identifies every such limit with \(g\).
For real frequency the squared transform modulus tends to
\(|\widehat h|^2\) by (4) and the Riemann-sum limit for \(p_m\).
Plancherel gives \(\|g\|_2^2=4/3\), proving strong \(L^2\) convergence.
Evenness of \(g\) makes the transforms of its real and imaginary parts
real on the real axis. Their squared moduli sum to \(|\widehat h|^2\).
After shifting and normalizing, this proves (1) for (6).
The signed pair thus gives \(ab=8/9\) by Section 1. To obtain
nonnegative kernels, the complex function \(g\) must lie in the first
quadrant almost everywhere, potentially after a constant phase rotation.

## 3. Discrete profiles and finite witnesses

Let \(Q_m\) be uniform on the jumps \(1,\dots,m\).
If \(U_m=\sum_{\ell\ge0}Q_m^{*\ell}\) and \(\mu_m=(m+1)U_m/2\),
then \(\mu_m*p_m=H_{\mathbb Z}\), the unit step on the nonnegative
integers. Indeed, \((m+1)p_m/2=H_{\mathbb Z}-Q_m*H_{\mathbb Z}\).
For symmetric unit-mass kernels with weighted autocorrelation \(A_{p_m}\),
the infinite profiles \(w_k=\mu_m*p_k\) give covering exactly one.

The renewal mass satisfies
\[
                  |\mu_m(j)-1|\le C e^{-c j/m}\quad(j\ge1) \tag{7}
\]
for absolute constants \(c,C>0\). In detail, for \(1\le j\le m\) the
renewal recursion gives \(U_m(j)=(1+1/m)^{j-1}/m\). Subsequent averages
preserve \(1/m\le U_m(j)\le e/m\). The residual time to the next renewal
is a Markov chain with states \(0,\dots,m-1\). Starting from any state
\(x\), restrict the last renewal strictly before time \(2m\) to a time
\(s=2m-\ell\), \(1\le\ell\le\lfloor m/2\rfloor\).
For each target residual \(y\in\{0,\dots,\lfloor m/2\rfloor\}\), the event
of renewal at \(s\) followed by a jump of length \(\ell+y\) has probability
at least \(1/m^2\), since \(s-x\ge1\). These events are disjoint as \(s\)
varies. The minorization has mass at least \(1/6\) for \(m\ge3\).
The transition over \(2m\) steps therefore contracts total variation
uniformly. Apply this to the test function \(U_m(2m-x)\), bounded by
\(e/m\), to get exponential convergence to a constant with error
\(O(m^{-1}e^{-c j/m})\). The constant follows from
\(\mu_m*p_m=H_{\mathbb Z}\). This proves (7).

Truncate \(\mu_m\) to \(0,\dots,N-1\). The weighted truncated energy
identity follows from (4), and the tail on \(N+s\), \(0\le s\le m-2\),
tends to \(\sum_{j>s}p(j)\) for a kernel \(p\). The sum of its squared
tails is \(\sum_j j p(j)-\frac12\sum_t |t|A_p(t)\), by the same identity
for \(\min(i,j)\) used in Section 1. The ramp has mean \((m-1)/3\)
and a symmetric row has mean \((m-1)/2\), so for the infinite profiles
\[
 a_m=\frac{2(2m+1)}{3(m+1)},\qquad
 b_m=1+\frac{2}{m}\left(\frac{m-1}{3}-\frac{m-1}{2}\right)
       =\frac{2m+1}{3m},
 \qquad
 a_mb_m=\frac89+\frac{2}{9m(m+1)}. \tag{8}
\]
If the rows in (4) are nonnegative and have positive masses, replace
\(w_{k,j}\) by \(1\) for \(j\ge N\) and by \(\max(w_{k,j},1)\) for
\(N-m+1\le j<N\). For \(q\le N-m\), all queried entries are unchanged.
For \(q\ge N-m+1\), all are at least one. By (7), the change in \(b\) is
\(O(e^{-c N/m})\), using a geometric series for the omitted tail and the
\(1/m\) in the definition of \(b\). Taking \(N=O(m\log m)\) makes the
change \(O(m^{-2})\). Rational rounding and a uniform upward correction
before \(N\) can make the additional error arbitrarily small at each fixed
width. Thus nonnegativity along any unbounded sequence of odd widths
implies the requested asymptotic rate along that sequence. By strong
\(L^2\) convergence it also implies nonnegativity of the pair in (6).

### Exact-arithmetic verification

Run this command from the repository root. It uses only the standard library.

    python3 experiments/erdos30/b2_kernels/ramp_pair.py

The eight pairs of integer rows were generated from the alternating roots
and rounded at scale \(S=10^{24}\). Passing the optional --generate flag
requires mpmath. The integer rows are exact input to the verifier, which
checks nonnegativity, symmetry, positive row masses and every covering
row up to \(N=16m\). It computes \(a,b,ab\) as rational numbers.

To build the profiles, let \(\varepsilon\) be the exact \(\ell^1\) error of
the rounded weighted autocorrelation from \(A_{p_m}\). This changes the
infinite covering by at most \((m+1)\varepsilon/2\), as
\(\|\mu_m\|_\infty\le(m+1)/2\). Compute the renewal recurrence on the
integer scale \(S\), rounding down from \(SU_m(0)=S\).
Induction bounds the renewal-mass error by \(j/S\) at step \(j\).
For each included profile entry add
\((m+1)(\varepsilon+(N+m-1)/S)/2\), raise the last \(m-1\) entries to at
least one, and round up. The verifier checks the resulting covering
inequalities directly by integer dot products.

| Width \(m\) | Certified upper bound for \(ab\), rounded up |
| ---: | ---: |
| 7 | 0.892857142858 |
| 15 | 0.889814814815 |
| 31 | 0.889112903226 |
| 63 | 0.888944003528 |
| 127 | 0.888902559056 |
| 255 | 0.888892293029 |
| 511 | 0.888889738259 |
| 1023 | 0.888889101024 |

Every checked value is at most \(10^{-12}\) above the ideal value in (8).
The width-1023 certificate gives \(\sqrt{ab}<0.942809155\).

## 4. Shapes and the sign question

The alternating roots give a broad factor and a peaked factor with
weights near \(0.894805\) and \(0.105195\). These are numerical
descriptions of the finite rows, with heights in the unit-mass normalization.

| \(m\) | Broad weight | Broad height near \(x=1/4\) | Broad center height | Peaked height near \(x=1/4\) | Peaked center height |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 127 | 0.894830 | 1.08350 | 1.33193 | 0.36510 | 10.14002 |
| 255 | 0.894811 | 1.08647 | 1.33445 | 0.36795 | 11.52090 |
| 511 | 0.894807 | 1.08796 | 1.33572 | 0.36935 | 12.89309 |
| 1023 | 0.894805 | 1.08870 | 1.33637 | 0.37004 | 14.26016 |

The peaked center heights grow by about \(1.37\) as the width doubles,
consistent with a logarithmic cusp. Strong \(L^2\) convergence alone
gives no pointwise cusp asymptotic. Formula (5) identifies the limiting
pair without fitting. The unresolved sign question is whether its inverse
Fourier transform stays in a quadrant, or whether the alternating
palindromic factors have nonnegative coefficients along an unbounded
sequence. The squared-modulus identities constrain the spectrum and
the total energy but leave those signs to be checked.

The framework is from
[Hou–Zhao, *An improved upper bound for finite Sidon sets via vector-valued smoothing*](https://arxiv.org/abs/2607.01169v3).
The ramp autocorrelation is \(4/3\) times the one-dimensional spherical
correlation function. Existence of an even complex half-support root for
this function, with signed real and imaginary parts allowed, was already
known. The result above selects an alternating product and identifies it
as the strong \(L^2\) limit of the two discrete rows.
[Ehm, Gneiting and Richards, *Convolution roots of radial positive definite functions with compact support*, Theorem 2.1(c) and Section 3.5](https://doi.org/10.1090/S0002-9947-04-03502-0).
