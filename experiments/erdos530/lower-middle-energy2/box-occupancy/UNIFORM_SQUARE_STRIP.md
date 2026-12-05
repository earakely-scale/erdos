# Occupied cells outside every affine square strip

Fix $0<a\le b<\infty$. Let $X\subseteq\{0,\ldots,7\}^r$ have $n$ points, let $p$ be prime, and suppose
$$
8^r\le (49r+1)n,\qquad a\le \rho=\frac{n}{p^2}\le b.
$$
Reduce the rows modulo $p$, draw $L:\mathbb F_p^r\to\mathbb F_p^2$ uniformly from **all** linear maps, and write $I=L(X)$. Put $R_p=\{u^2:u\in\mathbb F_p\}$, including zero. We prove on paper that
$$
\min_{A\ \mathrm{affine}}\frac{|I\setminus A(\mathbb F_p\times R_p)|}{p^2}
\ \ge\ \frac{a}{4(1+a)}-o_{\mathbb P}(1).
$$
The numerator counts distinct occupied cells. The denominator counts all cells of the plane. Uniformity means that for every fixed $\tau>0$, the supremum over eligible $X,p$ of the probability of falling below $a/(4(1+a))-\tau$ tends to zero as $r\to\infty$. The affine image can be selected after observing $L$.

## Collision means and variances

For the finite estimates assume $p>14$. Write $r_X(d)=|\{(x,x')\in X^2:x-x'=d\}|$ for each difference of the reduced rows, and $D=(X-X)\setminus\{0\}$. The digits embed in $\mathbb F_p$, so $r_X(0)=n$ and $\sum_{d\in D}r_X(d)=n(n-1)$. Equal differences correspond to equal pair sums by exchanging two entries of the quadruple. Each coordinate sum belongs to $[0,14]$, so reduction modulo $p$ reflects its equality, and the base-16 integer encoding has no carry. Thus the digit-box energy bound gives
$$
\sum_d r_X(d)^2\le 344^r.
$$
For the full box, the one-coordinate energy is $8^2+2\sum_{j=1}^7 j^2=344$, and the quadruple counts multiply across the $r$ coordinates. The energy bound and the reflection of pair-sum equality are Lean-checked. [Digit energy](../../../../ErdosSwarm/Erdos530DigitEnergy.lean) · [Reduction of pair sums](../../../../ErdosSwarm/Erdos530ParabolaPreimage.lean)

For each one-dimensional source subspace $\ell$ let $w_\ell=\sum_{d\in D\cap\ell}r_X(d)$ and put $B_X=\sum_\ell w_\ell^2$. Choose a coordinate nonzero on a generator of $\ell$. Evaluating that coordinate is injective on $\ell$. On $D\cap\ell$ its values lie in the 14 nonzero residues of $[-7,7]$. Cauchy–Schwarz on each line gives
$$
B_X\le14\sum_{d\in D}r_X(d)^2\le14(344^r-n^2)\le14\cdot344^r.
$$

Let $T$ be a uniform linear map to a space of size $q$. The number $C_T$ of ordered off-diagonal pairs with equal images is $\sum_\ell w_\ell\,\mathbf 1_{\{T\ell=0\}}$. It has moments
$$
\mathbb E C_T=\frac{n(n-1)}q,\qquad
\operatorname{Var}(C_T)=\frac{q-1}{q^2}B_X.
$$
The probability that a nonzero generator maps to zero is $1/q$, the single-difference calculation in the October sidon-palomar construction. Any two generators from distinct lines extend together to a basis, so their images are independent and uniform. Summing the means and covariances gives the displayed formulas, Lean-checked in task `t-33048cbd50`. [Weighted kernel variance and ordered collisions](../../../../ErdosSwarm/Erdos530KernelVariance.lean) · [October 2026 report, Proposition 7.2 and its box corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L819)

For a nonzero scalar form $h$ on the plane set
$$
m_h(t)=|\{x\in X:hLx=t\}|,\qquad
\Delta_h=\frac p{n^2}\sum_t\bigl(m_h(t)-n/p\bigr)^2.
$$
Use one form in each of the $p+1$ directions in the dual plane. Multiplying a form by a nonzero scalar permutes its level labels. For each fixed $h$, the map $hL$ is uniform among scalar maps, since the images under $L$ of a source basis are independent uniform plane points and $h$ has $p$ preimages per value. As $\sum_t m_h(t)^2=n+C_{hL}$ and $\sum_t m_h(t)=n$,
$$
\Delta_h=\frac p{n^2}(n+C_{hL})-1,\qquad
\mathbb E\Delta_h=\frac{p-1}{n},\qquad
\operatorname{Var}(\Delta_h)=\frac{p-1}{n^4}B_X .
$$

Write $f_y=|\{x\in X:Lx=y\}|$ and $Q(L)=\sum_y f_y^2$. Counting the $n$ diagonal pairs gives $Q(L)=n+C_L$. Taking $q=p^2$ yields
$$
\mathbb E\frac{Q(L)}n=1+\frac{n-1}{p^2},\qquad
\operatorname{Var}\!\left(\frac{Q(L)}n\right)=\frac{p^2-1}{p^4n^2}B_X.
$$

## A single event for every direction

For $\varepsilon,\eta>0$, Chebyshev's inequality and a union bound over the $p+1$ directions give
$$
\begin{aligned}
\Pr\!\left(\max_h\Delta_h\ge\frac{p-1}{n}+\varepsilon\right)
 &\le\frac{14(p^2-1)344^r}{n^4\varepsilon^2},\\
\Pr\!\left(\left|\frac{Q(L)}n-1-\frac{n-1}{p^2}\right|\ge\eta\right)
 &\le\frac{14(p^2-1)344^r}{p^4 n^2\eta^2}.
\end{aligned}
$$
Only the first estimate sums over directions. Write $\gamma_r=(49r+1)^3(344/512)^r$. The size assumption gives $344^r/n^3\le\gamma_r\to0$. Since $p^2=n/\rho$, the right sides are at most $14\gamma_r/(a\varepsilon^2)$ and $14b\gamma_r/\eta^2$, respectively. Also $n\ge 8^r/(49r+1)$, $p\ge\sqrt{n/b}$ and $(p-1)/n\le1/\sqrt{an}$. In particular $p>14$ eventually, uniformly in the sample.

Take $\varepsilon=\eta=\gamma_r^{1/4}$ and set $\delta=(p-1)/n+\varepsilon$. With probability at least $1-14(a^{-1}+b)\sqrt{\gamma_r}$, both $\max_h\Delta_h\le\delta$ and $|Q(L)/n-1-(n-1)/p^2|\le\eta$ hold. Both tolerances tend uniformly to zero. This proves $\max_h\Delta_h=o_{\mathbb P}(1)$ and $Q(L)/n=1+(n-1)/p^2+o_{\mathbb P}(1)$.

## From source mass to distinct occupied cells

Fix a map, a direction $h$ and any $S\subseteq\mathbb F_p$. Let $\theta=|S|/p$, let $M=\sum_{t\in S}m_h(t)$ be its source mass, and let $J=|I\cap h^{-1}(S)|$ count its occupied cells. Since the deviations $m_h(t)-n/p$ sum to zero,
$$
M-n\theta=\sum_t(\mathbf 1_S(t)-\theta)(m_h(t)-n/p).
$$
The first factor has sum of squares $p\theta(1-\theta)$. Cauchy–Schwarz gives $|M/n-\theta|\le\sqrt{\theta(1-\theta)\Delta_h}$. A second application, now over the $J$ occupied cells, gives $M^2\le J\sum_{y\in I\cap h^{-1}(S)}f_y^2\le JQ(L)$. These bounds include $S=\varnothing$ and $S=\mathbb F_p$.

On the event above, $Q(L)/n\le1+\rho+\eta$. With $u_+=\max(u,0)$, both bounds hold simultaneously for every $h,S$ and give
$$
\frac J{p^2}
\ge \frac{\rho}{1+\rho+\eta}
    \left(\theta-\sqrt{\theta(1-\theta)\delta}\right)_+^2
\ge \frac{\rho}{1+\rho}\,\theta^2-\sqrt{\delta}-\eta .
$$
Indeed, for $u\ge0$ and $0\le\theta\le1$ we have $(\theta-u)_+^2\ge\theta^2-2u$. Here $2u\le\sqrt\delta$, and replacing $\rho/(1+\rho+\eta)$ by $\rho/(1+\rho)$ changes the coefficient by at most $\eta$. Since $\sqrt\delta+\eta$ tends uniformly to zero, the largest deficit, allowing both choices to depend on the realized image, satisfies
$$
\max_{h,S}\left(\frac{\rho}{1+\rho}\left(\frac{|S|}{p}\right)^2
             -\frac{|I\cap h^{-1}(S)|}{p^2}\right)_+
=o_{\mathbb P}(1).
$$

For an invertible affine map $A(y)=By+c$, choose a nonzero $h$ annihilating $B(1,0)$ and put $\lambda=h(B(0,1))\ne0$. Then $A(\mathbb F_p\times R_p)=h^{-1}(h(c)+\lambda R_p)$, since the horizontal coordinate runs over the entire kernel line. Take $S$ to be the complement of $h(c)+\lambda R_p$. Each nonzero square has two roots, so $\theta=(p-1)/(2p)$. A singular affine image is contained in an affine line, and the complement of that line has the form $h^{-1}(S)$ with $\theta=1-1/p$. Thus on the same event every affine image leaves at least
$$
\frac{a}{1+a}\left(\frac{p-1}{2p}\right)^2-\sqrt{\delta}-\eta
$$
of **all plane cells** occupied outside it. This proves the asserted uniform lower bound.

The fixed-image theorem of task `t-65f6da74e7` and the dense sample with prescribed $L$ in `t-2d3c86f9c4` give exceptional-shift probability exactly $K/p$ for $K$ vertical offsets of the parabola. For the remaining question, choose a list of $K$ size-$p$ Sidon templates after $L$ and translate all of them by one common independent uniform shift. Let $M_j$ be the largest Sidon size in the full base-16 integer preimage of the $j$th translated template. For $K=o(p)$, $\max_j|M_j/p-(1-e^{-\rho})|$ tends uniformly to zero in probability for nonempty lists. Whether this holds for general lists of order $p$ remains open. [Fixed-image theorem](../../../../ErdosSwarm/Erdos530SquareStrip.lean) · [Prescribed digit projection](PRESCRIBED_PROJECTION.md) · [Shared-shift concentration for shorter lists](../../../../ErdosSwarm/Erdos530TemplateConcentration.lean)

For unrestricted sets in Erdős #530, Bailleul–Riblet proved the lower coefficient $1/(3\sqrt3)$. The October report gives the earliest proof of $2/(3\sqrt3)$ found in the available offline sources, followed by Park's independent proof. Phal–Gemini obtained an upper coefficient strictly below one. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Exact finite enumeration

Run the checker from the repository root with

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_uniform_square_strip.py
~~~

Over $\mathbb F_3^2$ it counts $M$ with multiplicity and $J$ from the distinct image cells for all $512$ source subsets, $81$ maps, four directions and eight scalar subsets. All $1{,}327{,}104$ cases satisfy $(pM-|S|n)^2\le |S|(p-|S|)(p\sum_t m_h(t)^2-n^2)$ and $M^2\le JQ(L)$. The denominator-free checks include the empty source. Over $\mathbb F_5$ it constructs all $15{,}625$ affine images of the square strip. The invertible maps give exactly the 60 distinct scalar strips and every singular image is contained in one. [Exact checker](check_uniform_square_strip.py)

For $X=\{0,\ldots,7\}^2$, $p=17$, direct fibre counts on all $83{,}521$ matrices give $\mathbb E\Delta_h=1/4$ for every direction and $\mathbb E[Q/64]=352/289$. Their variances are $64527/65536$ and $580743/668168$. The checker cross-checks them against separately enumerated ordered differences and checks both probability bounds at every positive observed deviation.

| Rank of $L$ | Number of maps | $\max_h\Delta_h$ |
|---:|---:|---:|
| 0 | 1 | 16 |
| 1 | 5,184 | 16 |
| 2 | 78,336 | $9/8$ |
