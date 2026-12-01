# Nonnegativity of the alternating ramp factors

## Theorem

For every odd \(m\ge3\), the alternating polynomial \(G_m\) from
[B2, Section 2](../b2_kernels/PROOF.md) has strictly positive real
coefficients. Its imaginary coefficients are zero at indices \(0\)
and \(m-1\) and strictly positive at all intervening indices.

Consequently the two symmetric nonnegative continuum kernels in B2,
equation (6), give the covering and energy values \(a=4/3\) and \(b=2/3\).
Their value of \(\sqrt{ab}\) is \(2\sqrt2/3\), answering Akwei's
question (i) with \(K=2\). At every odd width, the discrete kernels
give finite covering certificates with \(ab=8/9+O(m^{-2})\), by
the truncation in B2, Section 3.

The proof below is on paper. The seven small widths in Lemma 2 use
finite rational inequalities, reproducible offline with
`python3 check_small.py` from this directory.

## Lemma 1 (a uniform bound on the phase coefficients)

Let \(d=(m-1)/2\) and \(a_k=\nu_k/k\) for \(1\le k\le d\), in the
notation of [B2d](../b2d_sign/NOTES.md). The sequence \(a_k\) is
positive and increasing. For \(f(t)=t/(1-2t)^{3/2}\) one has
\[
                a_k\le \frac8m f(k/m).
\]

**Proof.** With \(t=k/m\), the change of variables in B2d, Theorem 2,
gives \(ma_k=\pi^{-1}\int_0^\infty \sinh(tu)W_m(u)\,du\).
The bracket \(W_m\) is positive and bounded above by \(J(T(u))\),
where \(T(u)=\sqrt{1+u}\,e^{-u/2}\) and
\(J(s)=\log((1+s)/(1-s))\). This gives monotonicity and reduces the
upper bound to
\[
 \frac{(1-2t)^{3/2}}{\pi t}\int_0^\infty
             \sinh(tu)J(T(u))\,du<8\qquad(0<t<1/2).
\]
The series for \(J\) gives
\(J(T)\le 2T+T[-\log(1-T^2)]\) by comparing
\(2/(2j+1)\le 1/j\) for \(j\ge1\).

For the \(2T\) term use
\(\sqrt{1+u}\le \sqrt u+1/(2\sqrt u)\).
For \(p=1/2,3/2\) and \(s=2t\),
\[
 \frac{(1-s)^{3/2}}{t}\int_0^\infty \sinh(tu)u^{p-1}e^{-u/2}\,du
 =2^p\Gamma(p)(1-s)^{3/2-p}
           \frac{1-((1-s)/(1+s))^p}{s}
 \le 2^{p+1}\Gamma(p+1).
\]
For \(p=3/2\) the inequality follows from Bernoulli's inequality and
\(1-(1-s)/(1+s)\le2s\). For \(p=1/2\) use
\(\sqrt{(1-s)/(1+s)}\ge1-s\), by squaring. The resulting bound
for the normalized \(2T\) contribution is \(7\sqrt{2/\pi}\).

For the remaining term, \(\sinh(tu)\le tu e^{tu}\) and
\((1-2t)^{3/2}e^{tu}\le e^{(u-3)_+/2}\), using
\(\log(1-2t)\le-2t\). For \(0<u\le2\) we have
\[
 1-T(u)^2=\int_0^u v e^{-v}\,dv\ge \tfrac12 u^2 e^{-u}.
\]
Using \(T\le1\), the normalized contribution from this interval is at
most
\[
 \frac1\pi\int_0^2 u(\log2+u-2\log u)\,du
       =\frac{14/3-2\log2}{\pi}.
\]
For \(u\ge2\), \(T^2\le3e^{-2}<1/2\), so
\(-\log(1-T^2)\le 2T^2\). Also
\((1+u)^{3/2}\le (1+u)^2/\sqrt3\) and
\(e^{(u-3)_+/2}\le e^{(u-2)/2}\). Thus the tail is at most
\[
 \frac{2e^{-1}}{\pi\sqrt3}\int_2^\infty u(1+u)^2e^{-u}\,du
       =\frac{122}{\pi\sqrt3\,e^3}.
\]
The sum of the three bounds is less than
\(28/5+10/9+61/50<8\), using
\(\pi>25/8\), \(\log 2>2/3\), \(\sqrt3>5/3\), and \(e^3>20\).
For the two logarithmic and exponential bounds one can use the
series for \(J(1/3)=\log2\) and \(e>163/60\), respectively. ∎

## Lemma 2 (bounds for the convolutions)

Write
\[
 B=\sum_{1\le k\le \lfloor d/2\rfloor}a_k,\qquad
 S=\sum_{\substack{k,l\ge1\\k+l\le d}} a_k a_l .
\]
Then \(B<1\) and \(S<2\).

**Proof.** Put \(q=\lfloor m/4\rfloor=\lfloor d/2\rfloor\) for odd
\(m\), and let
\[
 F(x)=\int_0^x f(t)\,dt
     =\frac{2x^2}{\sqrt{1-2x}\,(1+\sqrt{1-2x})^2}.
\]
For \(0\le x\le1/4\) the denominator is at least
\(1+3/(2\sqrt2)>2\), so \(F(x)\le x^2\). The function \(f\) is
increasing and convex on \([0,1/2)\) by differentiation. Each
summand \(f(k/m)/m\) is at most the integral over the interval of
length \(1/m\) centered at \(k/m\), provided that interval is in
\([0,1/2)\). This follows by integrating the convex midpoint
inequality for pairs of points equidistant from \(k/m\).

First assume \(m\ge17\). Set \(L=m^{-1}\sum_{k=1}^q f(k/m)\).
If \(m=4r+1\), then \(L\le F(1/4+1/(4m))\le 1/16+1/(4m)\).
Indeed \(1/4+1/(4m)\le4/15\) and \(f(4/15)<1\) by squaring.
If \(m=4r+3\), the last midpoint interval ends below \(1/4\),
so \(L\le1/16\). Thus \(B\le8L<1\) in both cases.

In the triangle \(k+l\le d\) at most one index exceeds \(q\).
For a fixed \(k>q\), write \(t=k/m>1/4\). If the sum on \(l\)
is nonempty, its last midpoint interval ends at
\((d-k+1/2)/m=1/2-t\). Hence
\[
 \frac1m\sum_{1\le l\le d-k} f(l/m)\le F(1/2-t)
                                      \le(1/2-t)^2 .
\]
The bound also holds for an empty sum. For \(1/4<t<1/2\) we have
\[
 f(t)(1/2-t)^2=\frac{t\sqrt{1/2-t}}{2\sqrt2}
          \le\frac1{12\sqrt3}<\frac1{20},
\]
since \(t\sqrt{1/2-t}\) is maximized at \(1/3\).
By Lemma 1, counting both orders of the large and small indices gives
\[
           S\le 64\left(L^2+\frac{d-q}{10m}\right).
\]
For \(m=4r+1\), \(d-q=r<m/4\) and the bracket is at most
\((1/16+1/68)^2+1/40<1/32\).
For \(m=4r+3\), \(d-q=r+1=(m+1)/4\) and the bracket is at most
\(1/256+1/40+1/680<1/32\). This proves \(S<2\).

For \(m=3,5,\dots,15\), replace \(a_k\) in both sums by
\[
             \frac{8k}{(m-2k)\lfloor\sqrt{m(m-2k)}\rfloor},
\]
a rational upper bound by Lemma 1. The table lists the resulting
upper bounds, as computed by the accompanying exact-arithmetic check.

| \(m\) | upper bound on \(B\) | upper bound on \(S\) |
|---:|---:|---:|
| 3 | 0 | 0 |
| 5 | 8/9 | 64/81 |
| 7 | 8/25 | 1792/1875 |
| 9 | 512/735 | 544384/540225 |
| 11 | 218/567 | 352516/321489 |
| 13 | 23816/38115 | 312199424/290550645 |
| 15 | 764/1859 | 137189432/120955835 |

All are strictly below the required thresholds. ∎

## Proof of the theorem

Let \(A(z)=(1-cz)^{1/2}(1-z)^{-2}\), where \(c=1+1/m\), and
\(V(z)=\sum_{k=1}^d a_k z^k\). By
[B2c, Theorem 3](../b2c_sign/NOTES.md), through degree \(d\) we have
\(G_m/c_m=A e^{iV}\), where \(c_m>0\).

The coefficients \(A_n\) of \(A\) are positive and increasing through
degree \(d\). To see this write
\((1-z)^{1/2}=1-\sum_{j\ge1}b_jz^j\) with \(b_j>0\), and
let \(u_n=\binom{2n}{n}/4^n\). Multiplication by \((1-z)^{-1}\)
gives \(1-\sum_{j=1}^n b_j=u_n\), and the binomial recurrence
gives \(j b_j=j u_j-(j-1)u_{j-1}\). For \(1\le j\le n\)
convexity gives \(c^j-1\le (j/n)(c^n-1)\). Thus for \(1\le n\le d\),
\[
 A_n-A_{n-1}=1-\sum_{j=1}^n c^j b_j
       \ge u_n-\frac{c^n-1}{n}\sum_{j=1}^n j b_j
       =(2-c^n)u_n>0,
\]
as \(c^n<e^{1/2}<2\). Also \(A_0=1\).

Use coefficientwise inequalities below only through degree \(d\).
Monotonicity of \(A_n\) and Lemma 2 give \(A V^2\le S A\)
coefficientwise. Since all coefficients of \(V\) are nonnegative,
\(A V^{2j+2}\le S A V^{2j}\) through that degree for each \(j\ge0\).
It follows that the magnitudes of successive terms of \(A\cos V\)
at each index decrease: the ratio of the factorial denominators
from one term to the next is \((2j+1)(2j+2)\ge2>S\).
The series is finite at each coefficient because \(V(0)=0\).
Pairing terms starting with the positive term of order \(V^4\) gives
\[
             [z^n]A\cos V\ge (1-S/2)A_n>0
                         \qquad(0\le n\le d).
\]

For the imaginary row let \(C=2B<2\). For \(1\le n\le d\), by
monotonicity of \(a_k\) and grouping ordered pairs by their smaller
index,
\[
 [z^n]V^2=\sum_{k=1}^{n-1} a_k a_{n-k}
       \le 2a_n \sum_{k=1}^{\lfloor n/2\rfloor}a_k\le C a_n .
\]
This also gives \(V^2\le C V\) at degree zero. Multiplying by
nonnegative series then yields \(V^3\le C V^2\le C^2 V\)
and \(A V^{2j+3}\le C^2 A V^{2j+1}\) for each \(j\ge0\).
The corresponding factorial ratio is \((2j+2)(2j+3)\ge6>C^2\).
Pairing terms from order \(V^5\) in \(A\sin V\) gives
\[
          [z^n]A\sin V\ge (1-C^2/6)[z^n]A V>0
                  \qquad(1\le n\le d),
\]
where the last inequality uses \(A_0a_n>0\).
The constant term is zero. Palindromicity of \(G_m\) proves the signs
on the whole row.

Each discrete row has positive mass, and the strong \(L^2\) limit
of the step functions in B2, Section 2, has nonnegative real and
imaginary parts almost everywhere because the nonnegative cone
in \(L^2\) is closed. Their masses are positive by the phase bound
\(0<\vartheta<\pi/2\) of that section. The positive normalizations
and weights in B2, equation (6), now give the stated continuum
kernels and values by B2, Section 1. B2, Section 3, applies to the
discrete rows at every odd width. ∎
