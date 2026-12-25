# Pointwise loads of lifted Singer targets via character sums on the $\mathbb F_{q^3}$ curve (Erdős #530, P8r)

This follows up [ORBIT_REACH4](ORBIT_REACH4.md) §5, which proved Theorem A for lifted Bose–Chowla targets and left the Singer targets of [ORBIT_REACH3](ORBIT_REACH3.md) §1 **[open]**.

**Outcome: answer (a)**, for every affine image, with **no** degenerate frequency at all.

- **[paper proof] Theorem A$_S$.** Let $q$ be an odd prime, $N=q^2+q+1$, and let $I$ be the lift to $[1,N]$ of an affine image $c\cdot\mathcal S+v$ of the Singer set. For every $x\in[1,N]\setminus I$, with $u=x/N$ and $f(u)=(1+2u-2u^2)/2$ as in ORBIT_REACH4,
$$\big|\psi_I(x)-f(u)\,\psi^{(N)}(x)\big|\ \le\ E_S(q)=O(q^{3/4}\log q),$$
  where $E_S(q)$ is the explicit quantity (5$_S$) below. Since $\psi^{(N)}(x)\ge(q-1)/2$ (Lemma 1$'$),
$$\psi_I(x)\ \ge\ \tfrac{q-1}{4}-E_S(q)\ =\ \tfrac q4-O(q^{3/4}\log q).$$
  The bound is positive once $q\ge2.218\cdot10^{11}$ [exact computation of (5$_S$)].
- **[paper proof] Lemma 1$'$.** Off $I$, $\psi^{(N)}(x)\in\{(q-1)/2,(q+1)/2\}$. The value $(q-1)/2$ occurs at $q(q+1)/2$ residues and $(q+1)/2$ at $q(q-1)/2$ residues.
- **[paper proof] Lemma D$'$ (no degeneracy).** At every residue off $I$, the curve is the graph of a fixed-point-free part of an involution $\sigma\in\mathrm{PGL}_2(\mathbb F_q)$. The point $\rho$ it produces is never $\mathbb F_q$-conjugate to $t$. So the only frequency whose character product is trivial is $(0,0)$; the **list of degenerate frequencies is empty**. This differs from Bose, which has one exceptional residue $z^*$ with $q$ degenerate frequencies. The Weil bound is $|S|\le5\sqrt q+3$, since the conductor has degree 6 rather than 4 or 5.
- **[exact computation]** Two checks support this:
  - Lemma 1$'$ and Lemma W$_S$ are asserted at every residue off $I$. At $q=5,7,11,13$ this covers all $N^2-1$ frequencies. At $q=31,43,61$ it covers all $0<\max|k_i|\le12$, 800 seeded random frequencies, and every pair of cubic characters. Each $q$ is run on the identity and one random affine image. The only frequencies with $|S|=|P_z|$ are two cubic frequencies at one residue at $q=7$. They are a small-$q$ accident: Weil allows them since $5\sqrt7+3>6=|P_z|$, and they do not recur at $q=13,31,43,61$, where $3\mid N$ and every cubic pair is checked.
  - Theorem A$_S$ is checked at **every** site $x\in[1,N]\setminus I$ for $q=101,211,503,1009$, identity and one random affine image each.
- **Measured vs. proved [exact computation].** The measured deviation is $1.1$–$1.3\sqrt q$, about the same as for Bose. The true error order stays **[open]**.

[Script](orbit_reach5.py) · [Log](orbit_reach5.log)

## Setting

Here $\mathbb F=\mathbb F_{q^3}=\mathbb F_q[t]/(t^3-r_1t-r_0)$, where $t$ generates $G=\mathbb F^*/\mathbb F_q^*$, a cyclic group of order $N$. Let $L:G\to\mathbb Z_N$ be $\log_t$. Put $V=\mathrm{span}_{\mathbb F_q}(1,t)$ and parametrise $\mathbb P(V)$ by $g\in\mathbb P^1(\mathbb F_q)$:
- $u_g=t+g$ for $g\in\mathbb F_q$;
- $u_\infty=1$;
- homogeneously, $[g_0:g_1]\mapsto g_0+g_1t$.

The Singer set is $\mathcal S=\{L(u_g)\}$, with $q+1$ points, as built by `orbit_reach3.Target("singer", …)`. The image point of $u_g$ is $b_g=\mathrm{lift}(cL(u_g)+v)$, with $\gcd(c,N)=1$ and the lift as in ORBIT_REACH3.

Fix $x\in[1,N]\setminus I$ and put $z=c^{-1}(x-v)$. Then $x+a\equiv b_g+b_h\pmod N$ with $a$ the image of $u_\gamma$ iff $u_gu_h\in t^z\,u_\gamma\,\mathbb F_q^*$. So
$$P_x=\{(g,h):g\ne h,\ u_gu_h\in W_z\},\qquad W_z=t^zV ,$$
and $|P_x|=2\psi^{(N)}(x)$. Identity (1) of ORBIT_REACH4, $\psi_I(x)=\frac12\#\{(g,h)\in P_x:x<b_g+b_h\le x+N\}$, holds verbatim, because the Singer image is Sidon mod $N$.

## 1. The curve [paper proof]

Identify $\mathbb P(\mathbb F)$ with $\mathrm{PG}(2,q)$ through the basis $1,t,t^2$. A product $u_gu_h=g_0h_0+(g_0h_1+g_1h_0)t+g_1h_1t^2$ is the binary quadratic form with roots $g,h$. So the products $u_g^2$ form a nondegenerate conic $\mathcal C$ (the Veronese image of $\mathbb P^1$), and the $u_gu_h$ with $g\ne h$ are its $q(q+1)/2$ external points.

$W_z$ is a line $\lambda_0a_0+\lambda_1a_1+\lambda_2a_2=0$. Hence $u_gu_h\in W_z$ iff $B(g,h)=0$, for the symmetric bilinear form $B$ with matrix $\begin{psmallmatrix}\lambda_0&\lambda_1\\\lambda_1&\lambda_2\end{psmallmatrix}$.

**Lemma 1$'$.** If $z\notin\mathcal S$, then $B$ is nondegenerate. In that case $h=\sigma(g)$ with $\sigma=JB\in\mathrm{PGL}_2(\mathbb F_q)$, where $J=\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}$. This $\sigma$ is an involution, $\sigma\ne\mathrm{id}$, $\mathrm{tr}\,\sigma=0$, and $|P_x|=q+1-\#\mathrm{Fix}(\sigma)\in\{q+1,q-1\}$.

*Proof.* There are three steps.
- *$G$ acts regularly on the lines.* $G$ acts regularly on the points of $\mathrm{PG}(2,q)$, and so, being a Singer cycle, also regularly on the lines. So $z\mapsto W_z$ is a bijection from $\mathbb Z_N$ onto the lines.
- *$z\in\mathcal S$ gives a tangent line.* If $t^z\propto u_{g_0}$, then $W_z=\{u_{g_0}u_h\}$ consists of $q+1$ split points, exactly one of them ($u_{g_0}^2$) on $\mathcal C$. So $W_z$ is tangent. A conic has exactly $q+1$ tangents and $|\mathcal S|=q+1$, so the tangent lines are exactly the $W_z$ with $z\in\mathcal S$.
- *The other lines are nondegenerate.* A degenerate $B=\ell\otimes\ell$ gives the tangent line at $u_{g_0}^2$, with $\ell(g_0)=0$. So for $z\notin\mathcal S$, $B$ is nondegenerate. Then $B(g,h)=0$ iff $h\propto J B g$, and the relation is symmetric, so $\sigma$ is an involution. $\sigma=\mathrm{id}$ would make $B$ alternating as well as symmetric, so $B=0$ ($q$ odd). $\mathrm{tr}(JB)=\lambda_1-\lambda_1=0$. The fixed points are the $g$ with $B(g,g)=0$, i.e. $W_z\cap\mathcal C$: two points for a secant, none for a passant.

The counts follow: a nondegenerate conic in $\mathrm{PG}(2,q)$, $q$ odd, has $q(q+1)/2$ secants and $q(q-1)/2$ passants. $\square$

Write $\sigma=\begin{psmallmatrix}\alpha&\beta\\\gamma&\delta\end{psmallmatrix}$. For $g\in\mathbb F_q$,
$$u_{\sigma(g)}\ \propto\ (\alpha g+\beta)+(\gamma g+\delta)t=(\alpha+\gamma t)(g+\rho),\qquad \rho=\frac{\beta+\delta t}{\alpha+\gamma t}=M(t),\quad M=\begin{psmallmatrix}\delta&\beta\\\gamma&\alpha\end{psmallmatrix}. \tag{2$_S$}$$
This covers $\sigma(g)=\infty$ too: the right side is then in $\mathbb F_q^*$. Here $\alpha+\gamma t\ne0$, and $\rho\notin\mathbb F_q$ because $\det\sigma\ne0$. So $\rho$ has degree 3, since $\mathbb F_{q^3}$ has no intermediate field.

**Lemma D$'$.** $\rho\notin\{t,t^q,t^{q^2}\}$.

*Proof.* $M$ is defined over $\mathbb F_q$, so it commutes with Frobenius.
- If $M(t)=t$, then $M$ fixes the three distinct points $t,t^q,t^{q^2}$ of $\mathbb P^1(\mathbb F)$, so $M=\mathrm{id}$ in $\mathrm{PGL}_2$. That means $\beta=\gamma=0$ and $\alpha=\delta$, so $\sigma=\mathrm{id}$, which contradicts Lemma 1$'$.
- If $M(t)=t^{q^j}$ with $j\in\{1,2\}$, then $M^3$ fixes $t,t^q,t^{q^2}$, so $M^3=\mathrm{id}$ in $\mathrm{PGL}_2$. But $\mathrm{tr}\,M=\alpha+\delta=\mathrm{tr}\,\sigma=0$, so $M^2=-\det M\cdot I$ is scalar. Hence $M=M^3(M^2)^{-1}=\mathrm{id}$, a contradiction as before. $\square$

## 2. The character sums [paper proof]

For $k\in\mathbb Z_N$, let $\chi_k(w)=e(kL(w)/N)$, a character of $\mathbb F^*$ that is trivial on $\mathbb F_q^*$. It is nontrivial iff $k\ne0$. Put
$$S_x(k_2,k_3)=\sum_{(g,h)\in P_x}e\Big(\frac{k_2b_g+k_3b_h}N\Big)=e\Big(\frac{(k_2+k_3)v}N\Big)\sum_{(g,h)\in P_x}\chi_{ck_2}(u_g)\chi_{ck_3}(u_h).$$

**Lemma W$_S$.** For every $x\in[1,N]\setminus I$ and $(k_2,k_3)\ne(0,0)$, $|S_x(k_2,k_3)|\le5\sqrt q+3$.

*Proof.* Put $\chi_2=\chi_{ck_2}$ and $\chi_3=\chi_{ck_3}$; they are not both trivial. By (2$_S$), each $g\in\mathbb F_q$ with $\sigma(g)\ne g$ contributes $\chi_3(\alpha+\gamma t)\,\Xi(X+g)$, where
$$\Xi(P)=\chi_2(P(t))\,\chi_3(P(\rho)).$$
By Lemma D$'$, $m_t\ne m_\rho$, so with $f=m_tm_\rho$ of degree 6, CRT gives $(\mathbb F_q[X]/f)^*\cong\mathbb F^*\times\mathbb F^*$. So $\Xi$ is a nontrivial character. The Weil bound of ORBIT_REACH4 §2 (Wan 1997, Thm 2.1) gives $|\sum_{a\in\mathbb F_q}\Xi(X+a)|\le5\sqrt q$. The rest of the sum changes this by at most 3:
- the term $g=\infty$ adds at most 1;
- the at most two fixed points of $\sigma$ in $\mathbb F_q$ are removed. $\square$

There is no analogue of Bose's exceptional set $\mathcal D$, so Lemma B needs no tail term.

## 3. From character sums to $\psi_I(x)$ [paper proof]

The argument of ORBIT_REACH4 §3 goes through word for word, with three changes:
- $N=q^2+q+1$, which is odd, so $\sum_k|\hat1_J(k)|\le1+H_{(N-1)/2}\le2+\ln N$;
- Lemma W$_S$ replaces Lemma W;
- $|P_x|\le q+1$.

**Lemma B$_S$.** For integer intervals $J_2,J_3\subseteq[1,N]$, the box count differs from $|P_x||J_2||J_3|/N^2$ by at most
$$\beta_S(q)=(5\sqrt q+3)(2+\ln N)^2 .$$
The lattice-area bound (4) of ORBIT_REACH4 does not depend on $I$; the script re-asserts it at every site. The $K$-box sandwich then gives
$$\big|\psi_I(x)-f(u)\psi^{(N)}(x)\big|\le E_S(q):=\min_{K\ge1}\Big[\frac{q+1}{2}\Big(\frac3N+\frac{2\lceil N/K\rceil}{N}\Big)+\frac{K\beta_S(q)}{2}\Big]\le\sqrt{2(q+1)\beta_S(q)}+O(1). \tag{5$_S$}$$
As in ORBIT_REACH4, $3/N$ is conservative; $1/N$ suffices. The lower bound follows from $f\ge\frac12$ on $[0,1]$ and $\psi^{(N)}\ge\frac{q-1}2$. $\square$

## 4. Exact comparison [exact computation]

From [orbit_reach5.log](orbit_reach5.log), at every site $x\in[1,N]\setminus I$; "dev" is $\max_x|\psi_I(x)-f(x/N)\psi^{(N)}(x)|$:

| $q$ | image | sites | $\min\psi_I$ | $\min\psi_I/q$ | dev | dev$/\sqrt q$ | dev$/q^{3/4}$ | $E_S(q)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 101 | identity | 10,201 | 21 | 0.2079 | 12.72 | 1.266 | 0.399 | 3,466 |
| 101 | $c=2686,v=247$ | 10,201 | 21 | 0.2079 | 12.06 | 1.200 | 0.379 | 3,466 |
| 211 | identity | 44,521 | 43 | 0.2038 | 17.69 | 1.218 | 0.320 | 6,319 |
| 211 | $c=27923,v=30676$ | 44,521 | 47 | 0.2227 | 15.91 | 1.095 | 0.287 | 6,319 |
| 503 | identity | 253,009 | 114 | 0.2266 | 26.72 | 1.191 | 0.252 | 12,513 |
| 503 | $c=96493,v=34829$ | 253,009 | 111 | 0.2207 | 26.11 | 1.164 | 0.246 | 12,513 |
| 1009 | identity | 1,018,081 | 230 | 0.2279 | 39.37 | 1.239 | 0.220 | 21,297 |
| 1009 | $c=996281,v=63931$ | 1,018,081 | 232 | 0.2299 | 37.10 | 1.168 | 0.207 | 21,297 |

The script asserts four things at every site: dev $\le E_S(q)$, $\psi_I\ge(q-1)/4-E_S(q)$, the exact split of $\psi^{(N)}$ values in Lemma 1$'$, and (4). At these $q$ the bound is vacuous, since $E_S(q)>q/4$.

**Lemma W$_S$ / Lemma D$'$ checks.** The largest $|S|/\sqrt q$ over all residues off $I$ and all checked frequencies:

| $q$ | 5 | 7 | 11 | 13 | 31 | 43 | 61 |
|---|---:|---:|---:|---:|---:|---:|---:|
| identity | 2.526 | 2.835 | 3.216 | 3.260 | 3.425 | 3.882 | 3.687 |
| affine | 2.526 | 2.835 | 3.216 | 3.260 | 3.564 | 3.735 | 3.774 |

- The bound is $5+3/\sqrt q$.
- At every residue, $P_z$ is asserted to be an involution graph, with $|P_z|\in\{q-1,q+1\}$ in the counts of Lemma 1$'$.
- $|S|<|P_z|$ holds at every residue and frequency except $q=7$, frequencies $(19,19)$ and $(38,38)$, at one residue (51 for the identity, 40 for the affine image). There $\chi_2=\chi_3$ is cubic, and $|S|=6=|P_z|\le5\sqrt7+3$. This is consistent with Lemma W$_S$, not a degeneracy, since $\Xi$ is nontrivial. At $q=13$, all frequencies are checked; at $q=31,43,61$, every cubic pair is included. None of these runs repeats it.

**At the $L=6$ Singer row of ORBIT_REACH3** ($q=1{,}679{,}479$): $\beta_S=6{,}097{,}179$ and $E_S=4{,}728{,}069$, against $(q-1)/4=419{,}870$. So Theorem A$_S$ is vacuous there, as Theorem A was for Bose.

## 5. Status and what stays open

- **[paper proof]** For the Singer family (every affine image, lifted to $[1,N]$), $\psi_I(x)\ge q/4-O(q^{3/4}\log q)$ at every $x\in[1,N]\setminus I$.
  - With $q+1\ge4m/5$, the conclusion of ORBIT_REACH4 §5 extends from Bose to Singer: for large $m$ these targets give no positive instance of (Q) at sites $x\le N$.
  - The crossover is astronomical: $q\ge2.2\cdot10^{11}$ for positivity alone, and $m\gtrsim10^{30}$ against (Q)'s $1080m^{7/8}$ term.
- **[open]** Two things stay open, as the task leaves them out of scope:
  - the true error order: the data give $\approx1.2\sqrt q$, while the proof gives $q^{3/4}\log q$;
  - sites $x\in(N,M]$, for Singer as for Bose.
- Out of scope: general Sidon $I$, Ruzsa images, the full chain.
  → Ruzsa images: [ORBIT_REACH8](ORBIT_REACH8.md) (P8u) proves Theorem A$_R$, $|\psi_I-f\psi^{(n)}|=O(\sqrt p\log^2p)$ at every $x\in[1,n]\setminus I$, with no degenerate frequency.

## Reproduce

From this directory:

```sh
python3 -B orbit_reach5.py > /tmp/orbit_reach5.log
cmp /tmp/orbit_reach5.log orbit_reach5.log
```

- Runtime: 1:09 wall time and 257 MB peak RSS, single process, on a shared 4-core host.
- Assertions must be enabled; the script refuses `-O`.
- It imports `orbit_reach3` (`Target`, `find_red`) and `orbit_reach4` (`f`) unchanged. The randomness is seeded.
