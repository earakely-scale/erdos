# Pointwise loads of lifted Bose–Chowla targets via character sums on the Lemma 1 curve (Erdős #530, P8q)

This follows up [ORBIT_REACH3](ORBIT_REACH3.md) §3, which left **[open]** the step from the exact mod-$N$ load (Lemma 1 there) to a pointwise lower bound for the *integer* load $\psi_I(x)$ of a lifted Bose–Chowla target.

**Outcome: answer (a)**, for every affine image.

- **[paper proof] Theorem A.** Let $q$ be an odd prime, $N=q^2-1$, and let $I$ be the lift to $[1,N]$ of an affine image $c\cdot\mathcal B+v$ of the Bose–Chowla set. For every $x\in[1,N]\setminus I$, with $u=x/N$,
$$\big|\psi_I(x)-f(u)\,\psi^{(N)}(x)\big|\ \le\ E(q)=O(q^{3/4}\log q).$$
  Here $f(u)=(1+2u-2u^2)/2\ge1/2$ is the density of $U_1+U_2-U_3$, and $E(q)$ is the explicit quantity (5) below. Since $\psi^{(N)}(x)\ge(q-3)/2$ (Lemma 1 of ORBIT_REACH3),
$$\psi_I(x)\ \ge\ \tfrac{q-3}{4}-E(q)\ =\ \tfrac q4-O(q^{3/4}\log q).$$
  So (a) holds with $c=1/4$ and every $\delta<1/4$. The bound is positive once $q\ge1.313\cdot10^{11}$ [exact computation of (5)].
- **[paper proof] Lemma D.** This is the nondegeneracy statement ORBIT_REACH3 §3 lacked. Every character product on the curve is nondegenerate except at **one** residue: $z^*$ with $t^{z^*}=2t-A$, i.e. the site $x^*=\mathrm{lift}(cz^*+v)$. There, exactly $q$ frequencies degenerate: $(k_2,k_3)=(-(q-1)j,(q-1)j)$, $1\le j\le q$. Their Fourier weight is below 1 in total, so they don't affect Theorem A.
- **[exact computation]** Two checks support this:
  - Lemma W's bound $|S|\le4\sqrt q+3$ and Lemma D's exceptional set are checked at every residue. At $q=7,11,13$ this covers all $N^2-1$ frequencies; at $q=31,43,61$ it covers $624+800+q$ frequencies per residue (all $0<\max|k_i|\le12$, 800 random, the $q$ of Lemma D). Each $q$ is checked on the identity and on a random affine image.
  - Theorem A is checked at **every** site $x\in[1,N]\setminus I$ for $q=101,211,503,1009,2003$, identity and one random affine image each.
- **Measured vs. proved [exact computation].** The measured deviation $\max_x|\psi_I-f\psi^{(N)}|$ is $1.0$–$1.6\sqrt q$, while $E(q)$ is of order $q^{3/4}\log q$. The true order of the error, $\sqrt q$ up to logs or not, is **[open]**.

[Script](orbit_reach4.py) · [Log](orbit_reach4.log)

## Setting

$\mathbb F=\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-At-B)$ with $t$ primitive, $L=\log_t:\mathbb F^*\to\mathbb Z_N$. The Bose set is $\mathcal B=\{L(t+\gamma):\gamma\in\mathbb F_q\}$, and $\gcd(c,N)=1$. Points of the image are $\mathrm{lift}(cL(t+\gamma)+v)$, the lift sending residue $r$ to $r$ if $r\neq0$ and to $N$ if $r=0$, as in ORBIT_REACH3. Write $b_g$ for the lifted point of $t+g$.

Fix $x\in[1,N]\setminus I$ and put $z=c^{-1}(x-v)\bmod N$; then $z\notin\mathcal B$. Let
$$P_x=\{(g,h)\in\mathbb F_q^2:\ g\ne h,\ t^z(t+\gamma)=(t+g)(t+h)\text{ for some }\gamma\in\mathbb F_q\}.$$
By Lemma 1 of ORBIT_REACH3, $|P_x|=2\psi^{(N)}(x)\in\{q-3,q-1\}$. For $(g,h)\in P_x$, the point $a=b+b'-x$ (with $b=b_g$, $b'=b_h$) is $\equiv$ the image point of $t+\gamma$ mod $N$. It is that point in $\mathbb Z$ iff $1\le b+b'-x\le N$. Sidon makes the pair unique for each $a$, so
$$\psi_I(x)=\tfrac12\,\#\{(g,h)\in P_x:\ x<b_g+b_h\le x+N\}. \tag{1}$$

## 1. The curve [paper proof]

**Lemma C.** Write $t^{-z}=w_0+w_1t$. Then $(g,h)$ satisfies the defining equation of $P_x$ (for some $\gamma$) iff
$$w_1gh+(w_0+w_1A)(g+h)+w_1B+(w_0+w_1A)A-1=0 .$$
- (i) If $w_1=0$, this is the line $g+h=1/w_0-A$.
- (ii) If $w_1\ne0$, it is $(g+e)(h+e)=\kappa$, where $e=(w_0+w_1A)/w_1$ and $\kappa=\mathrm{Nm}(t-e)+1/w_1$. Moreover $\kappa\ne0$.

*Proof.* The defining equation says $t^{-z}(t+g)(t+h)\in t+\mathbb F_q$, i.e. the $t$-coefficient of $(w_0+w_1t)\big((gh+B)+(g+h+A)t\big)$ is 1. Expanding with $t^2=At+B$ gives the displayed equation. Completing the product in (ii) gives $\kappa=e^2-Ae-B+1/w_1$, and $e^2-Ae-B=(t-e)(t^q-e)=\mathrm{Nm}(t-e)$.

Suppose $\kappa=0$. Then $(-e,h)\in P_x$ for each of the $q-1$ values $h\ne-e$, so $\rho:=(t-e)/t^z$ satisfies $\rho(t+h)\in t+\mathbb F_q$ for $q-1\ge2$ values of $h$. Write $\rho=\rho_0+\rho_1t$. The $t$-coefficient of $\rho(t+h)$ is $\rho_0+\rho_1(h+A)$, and it equals 1 for two distinct $h$. So $\rho_1=0$ and $\rho_0=1$, hence $t^z=t-e$ and $z\in\mathcal B$, a contradiction. $\square$

In case (ii) put $\tau=t-e\notin\mathbb F_q$ and $g'=g+e\in\mathbb F_q^*$. Then $h+e=\kappa/g'$ and
$$t+g=\tau+g',\qquad t+h=\tau+\kappa/g'=\tau\,(g'+\kappa/\tau)\,/\,g'. \tag{2}$$

**Lemma D (the only degeneracy).** In case (ii):
- $\kappa=\mathrm{Nm}(\tau)=\tau^{q+1}$ never happens, because $\kappa-\mathrm{Nm}(\tau)=1/w_1\ne0$;
- $\kappa=\tau^2$ happens for exactly one $z$, namely $z^*$ with $t^{z^*}=2t-A$.

These are the only cases in which $\kappa/\tau$ is $\mathbb F_q$-conjugate to $\tau$. At $z^*$, the map $g'\mapsto t+h$ is $t+h=(t+g)\cdot\tau/g'$.

*Proof.* $\kappa/\tau\in\{\tau,\tau^q\}$ iff $\kappa\in\{\tau^2,\mathrm{Nm}\,\tau\}$. Take $\kappa=\tau^2$. Then $\tau^2\in\mathbb F_q$ with $\tau\notin\mathbb F_q$, which forces $\tau^q=-\tau$, i.e. $\mathrm{Tr}(t-e)=A-2e=0$, so $e=A/2$. Then $\kappa=\tau^2=-\mathrm{Nm}\,\tau$, so $1/w_1=-2\,\mathrm{Nm}\,\tau$. Together with $w_0=w_1(e-A)=-w_1A/2$ this gives $t^{-z}=w_1\tau=-1/(2\tau^q)$. Hence $t^{z}=-2\tau^q=-2(A/2-t)=2t-A$. Conversely, $z^*$ gives exactly these $e,w_1$. Since $2t-A\notin t+\mathbb F_q$, $z^*\notin\mathcal B$, so it is a genuine off-$I$ site. The last claim follows from (2) with $\kappa/\tau=\tau$. $\square$

## 2. The character sums [paper proof]

For $k\in\mathbb Z_N$ let $\chi_k(w)=e(kL(w)/N)$, a character of $\mathbb F^*$. For $(k_2,k_3)\in\mathbb Z_N^2$ put
$$S_x(k_2,k_3)=\sum_{(g,h)\in P_x}e\Big(\frac{k_2b_g+k_3b_h}{N}\Big)=e\Big(\frac{(k_2+k_3)v}{N}\Big)\sum_{(g,h)\in P_x}\chi_{ck_2}(t+g)\,\chi_{ck_3}(t+h).$$
The lift does not matter here, because $e(kb/N)$ depends only on $b\bmod N$.

**Weil bound used.** If $\Xi$ is a nontrivial Dirichlet character modulo a monic $f\in\mathbb F_q[X]$ of degree $d\ge1$, then
$$\Big|\sum_{a\in\mathbb F_q}\Xi(X+a)\Big|\le(d-1)\sqrt q .$$
This is D. Wan, *Generators and irreducible polynomials over finite fields*, Math. Comp. 66 (1997), Thm. 2.1, with $n=1$. Proof sketch: $L(u,\Xi)$ is a polynomial of degree $\le d-1$; its $u$-coefficient is the sum; Weil's RH gives inverse roots of modulus $\le\sqrt q$. The one-character case is Katz (1989).

**Lemma W.** Let $(k_2,k_3)\ne(0,0)$, and exclude the pair $x=x^*$ with $(k_2,k_3)\in\mathcal D=\{(-(q-1)j,(q-1)j):1\le j\le q\}$. Then $|S_x(k_2,k_3)|\le4\sqrt q+3$. At $x=x^*$, for $(k_2,k_3)\in\mathcal D$, $|S_x|=|P_x|$.

*Proof.* Put $\chi_2=\chi_{ck_2}$ and $\chi_3=\chi_{ck_3}$. Since $c$ is a unit, these are not both trivial.

*Case (i), the line.* Here $t+h=-(g-\rho)$ with $\rho=t+1/w_0-A$. So $S$ is, up to a unimodular factor, $\sum_g\Xi(X+g)$ minus at most one diagonal term $g=h$, where
$$\Xi(P)=\chi_2(P(t))\,\chi_3(P(-\rho)) .$$
Here $-\rho=t^q-1/w_0$ is neither $t$ ($2t-A\notin\mathbb F_q$) nor $t^q$ ($1/w_0\ne0$). So $f=m_t\,m_{-\rho}$, of degree 4, and by CRT $(\mathbb F_q[X]/f)^*\cong\mathbb F^*\times\mathbb F^*$ via $P\mapsto(P(t),P(-\rho))$. Thus $\Xi$ is trivial iff $\chi_2=\chi_3=1$, and $|S|\le3\sqrt q+1$.

*Case (ii), the hyperbola.* By (2), the summand equals $\chi_3(\tau)\,\Xi(X+g')$ with
$$\Xi(P)=\chi_2(P(\tau))\,\chi_3(P(\kappa/\tau))\,\bar\chi_3(P(0)) .$$
The last factor is dropped if $\chi_3|_{\mathbb F_q^*}=1$. Then $f=\mathrm{lcm}(m_\tau,m_{\kappa/\tau},X)$ (respectively without $X$), so $\deg f\le5$.
- Summing $\Xi(X+a)$ over $a\in\mathbb F_q$ adds the term $a=0$. That term is $0$ if $X\mid f$; otherwise it has modulus 1.
- The diagonal $g=h$, i.e. $g'^2=\kappa$, removes at most 2 terms.

So $|S|\le4\sqrt q+3$ whenever $\Xi\ne1$.
- *Generic $\kappa$.* $m_\tau$, $m_{\kappa/\tau}$ and $X$ are distinct irreducibles, since $\kappa/\tau\notin\mathbb F_q$ and Lemma D applies. CRT gives $(\mathbb F_q[X]/f)^*\cong\mathbb F^*\times\mathbb F^*\times\mathbb F_q^*$, so $\Xi=1$ iff $\chi_2=\chi_3=1$.
- *$\kappa=\tau^2$ (only $z^*$).* $f=m_\tau X$ and $\Xi\leftrightarrow(\chi_2\chi_3,\ \bar\chi_3|_{\mathbb F_q^*})$. So $\Xi=1$ iff $c(k_2+k_3)\equiv0$ and $\chi_3$ is trivial on $\mathbb F_q^*=\langle t^{q+1}\rangle$. The latter means $(q-1)\mid ck_3$, i.e. $(q-1)\mid k_3$. This is exactly $\mathcal D$. On $\mathcal D$, Lemma D gives $\chi_2(t+g)\chi_3(t+h)=\chi_3\big((t+h)/(t+g)\big)=\chi_3(\tau)\bar\chi_3(g')=\chi_3(\tau)$, a constant, so $|S|=|P_x|$. $\square$

The degenerate products of Lemma D are real but harmless. They are the order-$(q+1)$ characters $\chi_3$ with $\chi_2=\bar\chi_3$, at a single site. This settles option (b) of the task in the negative: no degeneracy blocks the Weil route.

## 3. From character sums to $\psi_I(x)$ [paper proof]

**Lemma B (boxes).** For integer intervals $J_2,J_3\subseteq[1,N]$ and every $x\in[1,N]\setminus I$,
$$\Big|\#\{(g,h)\in P_x: b_g\in J_2,\ b_h\in J_3\}-|P_x|\frac{|J_2||J_3|}{N^2}\Big|\le\beta(q):=(4\sqrt q+3)(2+\ln N)^2+1. \tag{3}$$

*Proof.* Use finite Fourier on $\mathbb Z_N$ (the lift is a bijection $[1,N]\to\mathbb Z_N$): $1_J(b)=\sum_k\hat1_J(k)e(kb/N)$. For $k\ne0$, $|\hat1_J(k)|\le1/(N\sin\pi\|k/N\|)\le1/(2N\|k/N\|)$, so $\sum_k|\hat1_J(k)|\le1+H_{\lfloor N/2\rfloor}\le2+\ln N$. The count minus the main term is $\sum_{(k_2,k_3)\ne0}\hat1_{J_2}(k_2)\hat1_{J_3}(k_3)S_x(k_2,k_3)$.
- Off $\mathcal D$, Lemma W bounds it by $(4\sqrt q+3)(2+\ln N)^2$, since $\sum_{(k_2,k_3)\ne0}|\hat1_{J_2}(k_2)\hat1_{J_3}(k_3)|\le(2+\ln N)^2$.
- On $\mathcal D$ (only at $x^*$), $\|(q-1)j/N\|=\|j/(q+1)\|$, so the contribution is at most
$$|P_x|\sum_{j=1}^{q}\frac{1}{4N^2\|j/(q+1)\|^2}\le q\cdot\frac{2(q+1)^2\zeta(2)}{4N^2}=\frac{\pi^2q}{12(q-1)^2}<1 .\qquad\square$$

**Lattice area.** Let $\#D_x=\#\{(b,b')\in[1,N]^2:x<b+b'\le x+N\}=\sum_{s=x+1}^{x+N}\min(s-1,2N+1-s)$. Then
$$\big|\#D_x-N^2f(x/N)\big|\le N. \tag{4}$$
To see this, note $N^2f(x/N)=\int_x^{x+N}\min(y,2N-y)\,dy$, and each term differs from $\int_{s-1}^{s}$ by $1/2$. The script also asserts (4) at every site of every $q$ in the table.

**Proof of Theorem A.** Fix $K\ge1$ and cut $[1,N]$ (the $b$-range) into $K$ intervals $I_i$ of lengths $\ell_i\le\lceil N/K\rceil$. For $b\in I_i$, the admissible $b'$ form the interval $W(b)=[\max(1,x-b+1),\min(N,x+N-b)]$, which is nonempty. Both endpoints are monotone in $b$ and move by at most $\ell_i-1$ on $I_i$. Let $J_i^+=\bigcup_{b\in I_i}W(b)$ and $J_i^-=\bigcap_{b\in I_i}W(b)$, both intervals. Then
$$\ell_i|J_i^-|\ \le\ \sum_{b\in I_i}|W(b)|\ \le\ \ell_i|J_i^+|\ \le\ \ell_i|J_i^-|+2\ell_i^2 .$$
Sandwich the count (1) between $\sum_i\#(I_i\times J_i^\mp)$ and apply (3) to each box. With $\sum_b|W(b)|=\#D_x$, $\sum_i\ell_i^2\le N\lceil N/K\rceil$, (4) and $|P_x|=2\psi^{(N)}(x)\le q-1$, this gives
$$\big|\psi_I(x)-f(u)\psi^{(N)}(x)\big|\le E(q):=\min_{K\ge1}\Big[\frac{q-1}{2}\Big(\frac3N+\frac{2\lceil N/K\rceil}{N}\Big)+\frac{K\beta(q)}{2}\Big]. \tag{5}$$
Taking $K\approx\sqrt{2q/\beta}$ gives $E(q)\le\sqrt{2q\beta(q)}+O(1)=O(q^{3/4}\log q)$. The lower bound follows from $f\ge\frac12$ and $\psi^{(N)}\ge\frac{q-3}2$. $\square$

**Remarks.**
- The constant $c=\tfrac14$ is the right pointwise constant on all of $[1,N]$: as $u\to0$ or $u\to1$, $f(u)\to\tfrac12$ and $\psi^{(N)}\approx q/2$. The exact table confirms it: $\min_x\psi_I/q$ rises to $0.2366$ at $q=2003$, attained at $x/N\approx0$ or $\approx1$.
- On the host band of ORBIT_REACH3 ($u\approx0.25$ at $t=0$), Theorem A gives $\psi_I(x)\ge f(0.25)\frac{q-3}{2}-E(q)\approx0.344q-E(q)$. This matches the measured $0.3433m$ there.

## 4. Exact comparison [exact computation]

From [orbit_reach4.log](orbit_reach4.log), at every site $x\in[1,N]\setminus I$; "dev" is $\max_x|\psi_I(x)-f(x/N)\psi^{(N)}(x)|$:

| $q$ | image | sites | $\min\psi_I$ | $\min\psi_I/q$ | dev | dev$/\sqrt q$ | dev$/q^{3/4}$ | $E(q)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 101 | identity | 10,099 | 18 | 0.1782 | 10.16 | 1.011 | 0.319 | 2,825 |
| 101 | $c=7627,v=309$ | 10,099 | 20 | 0.1980 | 11.54 | 1.149 | 0.362 | 2,825 |
| 211 | identity | 44,309 | 43 | 0.2038 | 14.97 | 1.030 | 0.270 | 5,141 |
| 211 | $c=16651,v=12044$ | 44,309 | 46 | 0.2180 | 16.00 | 1.102 | 0.289 | 5,141 |
| 503 | identity | 252,505 | 113 | 0.2247 | 30.47 | 1.359 | 0.287 | 10,170 |
| 503 | $c=153283,v=39452$ | 252,505 | 110 | 0.2187 | 32.01 | 1.427 | 0.301 | 10,170 |
| 1009 | identity | 1,017,071 | 231 | 0.2289 | 50.77 | 1.598 | 0.284 | 17,311 |
| 1009 | $c=365627,v=747239$ | 1,017,071 | 235 | 0.2329 | 41.61 | 1.310 | 0.232 | 17,311 |
| 2003 | identity | 4,010,005 | 472 | 0.2356 | 66.90 | 1.495 | 0.223 | 28,942 |
| 2003 | $c=1157413,v=2999405$ | 4,010,005 | 474 | 0.2366 | 56.68 | 1.266 | 0.189 | 28,942 |

- Theorem A holds at every site: dev $\le E(q)$ is asserted. At these $q$ it is far from tight, and vacuous, since $E(q)>q/4$.
- Lemma 1's values $\psi^{(N)}\in\{(q-3)/2,(q-1)/2\}$ off $I$ are asserted. So is (4).

**Lemma W / Lemma D checks.** The largest $|S|/\sqrt q$ over all residues and all nondegenerate frequencies checked is:

| $q$ | 7 | 11 | 13 | 31 | 43 | 61 |
|---|---:|---:|---:|---:|---:|---:|
| identity | 2.268 | 2.863 | 3.031 | 3.551 | 3.704 | 3.640 |
| affine | 2.268 | 2.863 | 3.031 | 3.524 | 3.528 | 3.666 |

The bound is $4+3/\sqrt q$. In every run, the only residue where the $q$ frequencies of $\mathcal D$ give $|S|=|P_x|$ is $x^*=c\,L(2t-A)+v$, as Lemma D says.

**Against the $L=6$ numbers of ORBIT_REACH3 §2** ($q=1{,}679{,}609$):
- There $\beta=4{,}878{,}546$ and $E(q)=4{,}118{,}881$, against $(q-3)/4=419{,}902$, so Theorem A is vacuous at that row.
- The measured ratio there satisfies $|\psi^{\mathbb Z}/\psi^{(N)}-f|\le0.0016$, a deviation of at most about 1,344, i.e. $\approx1.04\sqrt q$. That is in line with the $1.0$–$1.6\sqrt q$ of the table above.

## 5. Status and what stays open

- **[paper proof]** For the Bose–Chowla family (every affine image, lifted to $[1,N]$): $\psi_I(x)\ge q/4-O(q^{3/4}\log q)$ at every $x\in[1,N]\setminus I$, and $\psi_I(x)=f(x/N)\psi^{(N)}(x)+O(q^{3/4}\log q)$. With $q\ge4m/5$, these targets give $\psi_I(x)\ge m/5-O(m^{3/4}\log m)$ at every site. That eventually exceeds (Q)'s allowance $\ell^3+1080m^{7/8}+3\ell$ of ORBIT_REACH2, so **for large $m$ the Bose family provably gives no positive instance of (Q)**. The crossover is astronomically large, though: roughly $m^{1/8}>5400$, i.e. $m\gtrsim10^{30}$, because of the $1080m^{7/8}$ term. At any computable row this remains the measured statement of ORBIT_REACH3.
- **[open]** Three things stay open:
  - the true error order: the data suggest $O(\sqrt q)$ up to logarithms, while the argument gives $q^{3/4}\log q$ (the $K$-box smoothing loses the square root);
    → settled up to logs in [ORBIT_REACH7](ORBIT_REACH7.md) (P8t): $O(\sqrt q\log^2 q)$ via the 2-D Fourier transform of the whole region; positive for $q\ge7.62\cdot10^8$.
  - sites $x\in(N,M]$, where the same proof applies with $f$ on $[1,2]$ but was not written out;
    → Written out for $(N,2N]$ in [ORBIT_REACH6](ORBIT_REACH6.md): Theorem A′ holds off $N+I$, where $\psi_I=0$ exactly.
  - Singer targets, where the analogous curve lives in $\mathbb F_{q^3}$ and was **not** checked here.
  - **Update (P8r).** [ORBIT_REACH5](ORBIT_REACH5.md) settles the Singer item: Theorem A$_S$ gives $\psi_I(x)\ge q/4-O(q^{3/4}\log q)$ at every $x\in[1,N]\setminus I$ for every lifted affine Singer image, with no degenerate frequency [paper proof].
- Out of scope, as in the task: general Sidon $I$, Ruzsa images, the full chain.

## Reproduce

From this directory:

```sh
python3 -B orbit_reach4.py > /tmp/orbit_reach4.log
cmp /tmp/orbit_reach4.log orbit_reach4.log
```

- Runtime: 6:30 wall time and 722 MB peak RSS, single process, on a shared 4-core host.
- Assertions must be enabled; the script refuses `-O`.
- It imports `orbit_reach3` (`Target`, `find_red`) unchanged. The randomness is seeded.
