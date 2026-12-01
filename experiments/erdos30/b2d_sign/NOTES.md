# Positivity of the alternating ramp root sums

This follows [B2c](../b2c_sign/NOTES.md) and uses the root ordering in
[B2](../b2_kernels/PROOF.md), §2. Both results are proved on paper
without numerical bounds or Lean formalization.

## Theorem 1

Let \(m\ge3\) be odd, \(d=(m-1)/2\), \(h=d+1\), and \(c=1+1/m\).
Write the upper-half-plane roots of
\(P_m(z)=\sum_{j=0}^{m-1}(j+1)z^j\) as \(r_j=e^{-A_j+i\theta_j}\), in
increasing argument. For every integer \(1\le k<h\),
\[
 \nu_k=2\sum_{j=1}^d(-1)^{j+1}\sinh(kA_j)\sin(k\theta_j)>0.
\]
Set \(T_m(x)=\sqrt{x^m(m+1-mx)}\) for \(0<x<c\) and \(T_m(x)=0\)
for \(x\ge c\). Write \(J(t)=\log((1+t)/(1-t))\) for \(0\le t<1\).
Then
\[
 \nu_k=\frac{k}{2\pi}\int_0^1
       (x^{-k-1}-x^{k-1})
       \bigl[J(T_m(x))-J(T_m(1/x))\bigr]\,dx.                 \tag{1}
\]

**Proof.** On the plane slit along \([0,c]\), choose the branch
\[
 \Phi(z)=i\sqrt m\,z^d(c-z)\sqrt{\frac{-z}{c-z}}
\]
with the principal square root. Its argument \(-z/(c-z)\) lies off
the nonpositive real axis in this domain. Indeed its imaginary part is
\(-c\,\operatorname{Im}z/|c-z|^2\), and the real axis outside \([0,c]\)
maps to positive values. On the upper bank of the slit the value of
\(\Phi\) is \(T_m(x)\), and on the lower bank it is \(-T_m(x)\).

We have \(\Phi^2=z^m(m+1-mz)\). Its derivative on the real interval
\((0,c)\) is \(m(m+1)x^{m-1}(1-x)\), so \(T_m(x)<1\) there except
at \(x=1\), where it equals one. The identity
\(1-\Phi^2=(1-z)^2P_m(z)\) gives all poles off the slit of
\[
 L(z)=\frac{2\Phi'(z)}{1-\Phi(z)^2}
     =\frac{\Phi'(z)}{1+\Phi(z)}+\frac{\Phi'(z)}{1-\Phi(z)}.
\]
These are the simple roots of \(P_m\). The residue is \(+1\) at
\(\Phi=-1\) and \(-1\) at \(\Phi=1\). In the unit disk off the positive
axis the branch agrees with \(z^{m/2}(m+1-mz)^{1/2}\), with
\(\arg z\in(0,2\pi)\) and the second factor principal. Both choices
square to the same function and have the same upper bank value for
\(0<x<1\). By B2c, Lemma 1a, the roots with residue \(+1\) are precisely
\(v_j=r_j\) for odd \(j\) and \(v_j=\overline{r_j}\) for even \(j\).
Those with residue \(-1\) are their conjugates.

For \(f(z)=z^k+z^{-k}\), the sum of residues of \(fL\) off the slit is
\(\sum_j (f(v_j)-f(\overline{v_j}))=-2i\nu_k\).
Integrate \(fL\) on a large positively oriented circle and clockwise
around the removed slit. The large-circle integral tends to zero since
\(\Phi\sim-i\sqrt m\,z^h\) and \(fL=O(|z|^{k-h-1})\).
The small endpoint arcs tend to zero by
\(fL=O(|z|^{m/2-k-1})\) near \(0\) and
\(fL=O(|z-c|^{-1/2})\) near \(c\). The upper bank runs from left to
right. Away from \(1\), \(L\) there is \((J(T_m(x)))'\), and its lower
bank value is the negative of this derivative. At \(1\) the upper
analytic extension has
\(\Phi(z)=1-m(m+1)(z-1)^2/4+O((z-1)^3)\), so \(L\) has residue
\(-2\) there. The lower extension has residue \(+2\).
Detour around \(1\) with equal-radius semicircles, both clockwise.
Their contributions cancel in the limit because the residues of \(fL\)
are opposite. The residue theorem gives
\[
 -2i\nu_k=\frac{1}{\pi i}\operatorname{PV}\int_0^c
                f(x)(J(T_m(x)))'\,dx ,
\]
where the principal value deletes \((1-\epsilon,1+\epsilon)\).

Integration by parts on the two intervals turns the integral into
\(-\int_0^c f'(x)J(T_m(x))\,dx\). At \(0\) the endpoint product is
\(O(x^{m/2-k})\), and at \(c\) it tends to zero since \(J(T_m(c))=0\).
At \(1\),
\(J(T_m(x))=-2\log|x-1|+\log(8/(m(m+1)))+O(|x-1|)\),
so the two boundary terms from the deletion cancel in the limit.
The resulting integral converges at each endpoint and at \(1\).
Extend the integral above \(1\) to infinity using \(J(T_m(x))=0\)
for \(x\ge c\) and substitute the reciprocal variable there.
Differentiating \(f(1/x)=f(x)\) gives
\(f'(1/x)/x^2=-f'(x)\), which yields (1).

For \(x=e^{-u}\) with \(u>0\) and \(1/x<c\), the difference of the
squares is
\[
 T_m(x)^2-T_m(1/x)^2
   =2\bigl[m\sinh((m+1)u)-(m+1)\sinh(mu)\bigr]>0.
\]
Here \(s\mapsto \sinh(s)/s\) is strictly increasing for \(s>0\), as
seen from its power series. If \(1/x\ge c\), the second square is
zero and the first is positive. Thus the bracket of (1) is strictly
positive by monotonicity of \(J\). The remaining factor is positive on
\((0,1)\) as well. ∎

## Theorem 2

Let \(\nu_{m,k}\) denote the sum above. For odd \(m\to\infty\) and
integers \(1\le k<h\) with \(k/m\to a\in(0,1/2)\),
\[
 \lim_{m\to\infty}\nu_{m,k}
   =\frac{a}{\pi}\int_0^\infty \sinh(au) W(u)\,du>0,\qquad
 W(u)=J\bigl(\sqrt{e^{-u}(1+u)}\bigr)
      -J\bigl(\sqrt{e^u\max(1-u,0)}\bigr).                    \tag{2}
\]
For \(k/m\to0\) one has the positive limiting constant
\[
 \lim_{m\to\infty}\frac{m^2}{k^2}\nu_{m,k}
   =\frac1\pi\int_0^\infty u W(u)\,du.                       \tag{3}
\]

**Proof.** Change variables \(x=e^{-u/m}\) in (1). This gives
\(\nu_{m,k}=(k/(\pi m))\int_0^\infty \sinh(ku/m)W_m(u)\,du\),
where \(W_m(u)=J(T_m(e^{-u/m}))-J(T_m(e^{u/m}))\). The two squared
arguments of \(J\) are
\(e^{-u}(1+m(1-e^{-u/m}))\) and \(e^u\max(1-m(e^{u/m}-1),0)\).
Hence \(W_m(u)\to W(u)\) for every \(u>0\). The limiting bracket
is strictly positive. For \(0<u<1\) the difference of the squares is
\(2(u\cosh u-\sinh u)>0\), since its derivative is \(2u\sinh u>0\)
and it vanishes at zero. For \(u\ge1\) the second square is zero.

We have \(0<W_m(u)\le J(\sqrt{e^{-u}(1+u)})\) by Theorem 1 and
\(m(1-e^{-u/m})\le u\). This upper bound is \(O(1+|\log u|)\) near
zero by Taylor expansion and \(O(\sqrt{1+u}\,e^{-u/2})\) at infinity
since \(J(t)=O(t)\) near zero. In either limit statement choose
\(a<b<1/2\), where \(a=0\) for (3). For all sufficiently large \(m\),
both \(\sinh(ku/m)\) and \(\sinh(ku/m)/(k/m)\) are bounded by
\((1+u)e^{bu}\). Dominated convergence gives (2) and (3), using
\(\sinh(ku/m)/(k/m)\to u\) in (3). ∎

## Scope of the sign result

Theorem 1 proves the signs of the imaginary parts of the logarithmic
recursion coefficients in B2c, Theorem 3. In particular,
\(\operatorname{Im}\beta_1=\nu_1/m>0\). The later coefficients involve
products from the sine and cosine expansions of \(e^{iV}\), with
alternating signs. Positivity of both kernel rows for an unbounded
family, and Akwei's fixed-two-kernel question, remain open here.
Formula (2) gives an absolutely convergent real integral for further
continuum estimates.
