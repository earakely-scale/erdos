# B2c: signs of the alternating two-kernel family (work in progress)

Task t-3e25885b26. Notation follows `../b2_kernels/PROOF.md`: odd \(m\ge3\),
\(h=(m+1)/2\), \(P_m(z)=\sum_{j<m}(j+1)z^j\) with upper-half-plane roots
\(r_k=q_ke^{i\theta_k}\) (\(1\le k\le (m-1)/2\), increasing argument),
\(A_k=-\log q_k>0\), \(v_k=r_k\) (odd \(k\)) or \(\overline{r_k}\) (even \(k\)), and
\(G_m(z)=c_m\prod_k(1-(v_k+v_k^{-1})z+z^2)=\sum_j g_jz^j\) with \(c_m>0\) and
\(|G_m(1)|=1\). The two kernel rows are \(\operatorname{Re}g_j\) and \(\operatorname{Im}g_j\).
Also \(p(z)=\sum_{j<m}(m-j)z^j=z^{m-1}P_m(1/z)\) and \(c=1+1/m\).

**Status.** This file does not prove nonnegativity for all \(m\), or for an
infinite family. It proves (Lean: none; on paper: below) an exact factorization and
recursion that reduce the sign question to one real sequence \(\nu_k\).
It also gives a sufficient condition and extends the numerical evidence to every odd
\(m\le 401\). It stops where the last section says.

## Theorem 1 (Blaschke factorization)

Let \(R=\{1/\overline{r_k}: k\text{ odd}\}\cup\{1/r_k: k\text{ even}\}\). Then
\[
  G_m(z)=c_m\,p(z)\,B(z),\qquad B(z)=\prod_{w\in R}\frac{z-1/\overline w}{z-w},
  \qquad |w|>1\ (w\in R).
\]
*Proof.* \(1-(v+v^{-1})z+z^2=(z-v)(z-1/v)\), so the roots of \(G_m\) are the \(v_k\)
(inside the disk) and the \(1/v_k\) (outside). The polynomial \(p\) is monic of degree
\(m-1\), and its roots are \(1/r\) for every root \(r\) of \(P_m\), so
\(\{1/r_k,1/\overline{r_k}\}_k\). Its roots \(1/r_k\) (odd \(k\)) and
\(1/\overline{r_k}\) (even \(k\)) are exactly the \(1/v_k\). The remaining roots form
\(R\), and for \(w\in R\) the reflected point \(1/\overline w\) is \(r_k=v_k\) (odd) or
\(\overline{r_k}=v_k\) (even). So \(G_m/c_m\) and \(pB\) are monic with the same roots.
Finally \(|w|=1/q_k>1\). ∎

*Reformulation.* By PROOF.md (3) the inside roots \(v_k\) have arguments in
\((2\pi j/m-\pi/(2m),\,2\pi j/m+\pi/(2m))\) for \(j=k\) (odd \(k\)) or \(j=m-k\)
(even \(k\)), so exactly the odd \(j\in[1,m-2]\). In words, \(G_m\) keeps the
ramp root near \(e^{2\pi ij/m}\) inside the disk for odd \(j\) and outside for even
\(j\ne0\). (Checked numerically in `blaschke.log`.)

**Lemma 1a (half equation).** Take \(\arg z\in(0,2\pi)\) and the principal square
root, and set \(\Phi(z)=z^{m/2}(m+1-mz)^{1/2}\) on the open unit disk minus
\([0,1)\). Then the inside roots \(v_k\) of \(G_m\) are exactly the roots of
\(P_m\) with \(\Phi=-1\), and the other roots of \(P_m\) have \(\Phi=+1\). (Note
\(1-\Phi^2=(1-z)^2P_m(z)\).)
*Proof.* In PROOF.md (3), \(r_k\) solves \(F(\log r_k)=2\pi ik\) with
\(F(w)=mw+\log(m+1-me^w)\) and \(\arg r_k\in(0,\pi)\). Since \(|r|<1\), the second
logarithm is principal, so \(\Phi(r_k)=e^{F/2}=(-1)^k\). With \(\arg\) in
\((0,2\pi)\), \(\overline{r_k}\) has \(m\log\overline{r_k}=2\pi im+\overline{m\log r_k}\),
so \(\Phi(\overline{r_k})=e^{i\pi(m-k)}=(-1)^{m-k}\). For odd \(m\) both chosen roots
(\(r_k\), \(k\) odd; \(\overline{r_k}\), \(k\) even) give \(-1\), and both others give
\(+1\). ∎ (`halfeq.py 7 15 63` → `halfeq.log`.) So the alternating choice is the
branch \(1+\Phi=0\) of the factorization \((1-z)^2P_m=(1-\Phi)(1+\Phi)\). This may be
the handle for a contour-integral treatment of \(\nu_k\), which is a sum over these
roots.

## Corollary 2 (sufficient condition)

Let \(B(z)=\sum_n\beta_nz^n\) (radius \(\min_R|w|>1\)). Then \(\beta_0=1/m\) and
\[
  g_j=c_m\sum_{l=0}^{j}(m-j+l)\,\beta_l\qquad(0\le j\le m-1).
\]
If \(\beta_l\) lies in the closed first quadrant for \(0\le l\le h-1\), then both rows
are nonnegative, the real row is positive, and both row masses are positive.

*Proof.* \(\beta_0=B(0)=\prod_R|w|^{-2}\). \(P_m\) has no real roots (PROOF.md §2), so
\(R\) and \(\overline R\) are disjoint with union the roots of \(p\). Hence
\(\prod_R|w|^2=\prod_{p(\rho)=0}|\rho|=p(0)/1=m\). The coefficient formula is the
Cauchy product of \(p\) and \(B\), with \(\sum_{i\le j}(m-i)\beta_{j-i}\) reindexed by
\(l=j-i\). For \(j\le h-1\) only \(\beta_l\) with \(l\le h-1\) enter, all weights are
positive, and the \(l=0\) term contributes \((m-j)c_m/m>0\) to the real part.
\(G_m\) is palindromic, which covers \(j\ge h\). The imaginary mass is
\(\operatorname{Im}G_m(1)\ge0\). It is zero only if every \(g_j\) is real, which is
impossible since \(v_1=r_1\) is a root while \(\overline{r_1}\) (inside the disk, and
not among the \(v_k\), whose arguments are separated by (3)) is not. ∎

## Theorem 3 (exact recursion; the alternation lives in one real sequence)

For \(k\ge1\) put
\[
 \nu_k=2\sum_{k'=1}^{(m-1)/2}(-1)^{k'+1}\sinh(kA_{k'})\sin(k\theta_{k'}).
\]
Then for \(1\le j\le m-1\),
\[
 j\,g_j=\sum_{k=1}^{j}\Bigl(2-\tfrac12c^k+i\nu_k\Bigr)g_{j-k},\qquad
 n\,\beta_n=\sum_{k=1}^{n}\Bigl(\tfrac12c^k+i\nu_k\Bigr)\beta_{n-k},
\]
equivalently, modulo \(z^m\),
\[
 G_m(z)\equiv c_m\,(1-cz)^{1/2}(1-z)^{-2}e^{iV(z)},\qquad
 B(z)\equiv\tfrac1m(1-cz)^{-1/2}e^{iV(z)},\qquad V(z)=\sum_{k<m}\frac{\nu_k}{k}z^k.
\]

*Proof.* (a) Power sums. \(P_m(0)=1\) gives \(P_m(z)=\prod_r(1-z/r)\) over its
roots, and \((1-z)^2P_m=1-(m+1)z^m+mz^{m+1}\), so
\(\log P_m=-2\log(1-z)+O(z^m)\). Comparing \(-\sum_r r^{-k}/k\) gives
\(\sum_rr^{-k}=-2\) for \(1\le k\le m-1\). Likewise \(p(z)=m\prod_r(1-rz)\), and
\((1-z)^2p=m-(m+1)z+z^{m+1}\), so \(\log(p/m)=\log(1-cz)-2\log(1-z)+O(z^{m+1})\).
This gives \(\sum_rr^k=c^k-2\) for \(1\le k\le m\).
(b) \(zp'/p=\sum_\rho z/(z-\rho)=-\sum_{k\ge1}z^k\sum_\rho\rho^{-k}\) over the roots
\(\rho=1/r\) of \(p\). By (a) its \(k\)-th coefficient is \(2-c^k\) (\(k\le m\)).
(c) \(zB'/B=\sum_{w\in R}\bigl(\tfrac{z}{z-1/\bar w}-\tfrac{z}{z-w}\bigr)\) has
\(k\)-th coefficient \(\mu_k=\sum_R(w^{-k}-\overline w^{\,k})\). Write
\(w=e^{A}e^{i\varepsilon\theta}\) with \(\varepsilon=+1\) (odd index), \(-1\) (even).
Then \(\mu_k=-2\sum\sinh(kA)\,(\cos k\theta-i\varepsilon\sin k\theta)\), so
\(\operatorname{Im}\mu_k=\nu_k\). Also
\(\operatorname{Re}\mu_k=\tfrac12\sum_\rho\rho^{-k}-\tfrac12\sum_\rho\rho^{k}
=\tfrac12(c^k-2)-\tfrac12(-2)=\tfrac12c^k\) for \(k\le m-1\), because
\(R\cup\overline R\) is the root set of \(p\) and \(\sum_\rho\rho^k=\sum_rr^{-k}\).
(d) \(zG'/G=zp'/p+zB'/B\) has coefficient \(2-c^k/2+i\nu_k\) for \(k\le m-1\).
Comparing coefficients of \(zG'=G\cdot(zG'/G)\) gives the recursion, and the same
for \(B\) with (c) alone. Integrating gives the closed forms, since
\(\sum_k 2z^k/k=-2\log(1-z)\) and \(\sum_k c^kz^k/(2k)=-\tfrac12\log(1-cz)\). ∎

*Consequences.* The real parts of all recursion coefficients are explicit and,
for \(k\le h\), positive: \(2-c^k/2\ge2-\sqrt e/2>1.17\) and \(c^k/2>0\). Every
effect of the alternating choice of roots sits in \(\nu\). For example
\(\beta_1=(c/2+i\nu_1)/m\), so \(\operatorname{Im}\beta_1>0\iff\nu_1>0\). The factor
\((1-cz)^{-1/2}\) explains the \(x^{-1/2}\) profile of \(\beta\).

## Computations (high-precision floating point, not certified)

All scripts use mpmath at \(m+40\) digits. Run them from this folder.
`../b2_kernels/ramp_pair.py` remains the only exact-arithmetic certificate (8 widths).

| script / log | what it shows |
|---|---|
| `sweep.py 3 151` → `sweep_3_151.log` | every odd \(m\le151\): both rows strictly increasing on \(0\le j<h\) (cols 4–5), hence positive (stronger than nonnegativity) |
| `betasweep.py 3 101`, `103 401` → `beta_*.log` | every odd \(m\le401\): \(m\beta_0=1\) and all \(\beta_n\), \(n<h\), in the open first quadrant (col 5), so Corollary 2 applies |
| `preccheck.py 51 101 201` → `preccheck.log` | recomputing at \(2m+80\) digits changes \(\beta\) by \(<10^{-88}\), against \(\min\operatorname{Im}\beta_n\ge7\cdot10^{-7}\) |
| `blaschke.py 63` → `blaschke.log` | Theorem 1 to \(10^{-92}\); inside roots sit at odd \(j\) |
| `recur.py 5 … 127` → `recur.log` | \(\operatorname{Re}\mu_k=c^k/2\) and the recursion of Theorem 3 to roundoff; \(\nu_k>0\) and increasing on \(1\le k<h\) |
| `nuscale.py 63 … 511` → `nuscale.log` | \(\nu_{\lfloor xm\rceil}\) converges: \(\nu(0.1)\approx0.061\), \(\nu(0.2)\approx0.288\), \(\nu(0.3)\approx0.92\), \(\nu(0.4)\approx3.6\), \(\nu(0.45)\approx11.6\), and \(m^2\nu_1\to\approx5.74\) |

Observed: \(\arg\beta_n\) is nondecreasing on \(n<h\) (\(m=63,127,255\)), and
\(\sqrt{n/m}\,m\beta_n\) tends to a profile \(\psi(n/m)\) with
\(\operatorname{Re}\psi\in[0.57,0.78]\) and \(\operatorname{Im}\psi\approx7x^2\operatorname{Re}\psi\)
near 0.

## Where it stops, and the plan

Not proved: \(\beta_n\in\)Q1 (or the row signs directly) for all \(m\), or for
any infinite family. The recursion does not close by a naive induction.
\(\nu_k\) grows sharply as \(k\to h\) (it is about 124 at \(m=63\), \(k=31\)),
and the peaked row's centre height grows about logarithmically in \(m\)
(PROOF.md §4, numerical), which suggests that \(\operatorname{Re}g/\operatorname{Im}g\)
at the centre tends to 0. So any argument must be sharp there. Suggested next steps, each a
checkable sub-task:

1. Prove \(\nu_1>0\) for all odd \(m\) (equivalently \(\operatorname{Im}\beta_1>0\)).
   This is a delicate alternating sum, of size \(\approx5.74/m^2\) against terms of
   size \(\approx(k/m)\log k/m\).
2. Prove \(\nu_k>0\) for \(1\le k<h\). The formal continuum limit is
   \(\nu(x)=2\sum_k(-1)^{k+1}\sinh(xa_k)\sin(xb_k)\) with \(e^{s_k}=1+s_k\)
   (conditionally convergent, not yet justified).
3. In the continuum, \(\rho\propto K*\cos_*V\) and \(K*\sin_*V\) with an explicit
   positive \(K\) (limit of \((1-cz)^{1/2}(1-z)^{-2}\)). Prove first-quadrant
   values on \((0,1/2)\) by interval arithmetic plus tail bounds on \(\nu\).
   Then transfer to all large \(m\) by a quantitative version of the convergence in
   PROOF.md §2, and cover small \(m\) by exact checks.
