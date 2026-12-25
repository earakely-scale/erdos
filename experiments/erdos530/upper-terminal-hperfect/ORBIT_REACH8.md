# Pointwise loads of lifted Ruzsa targets (Erdős #530, P8u)

This follows up [ORBIT_REACH3](ORBIT_REACH3.md) l.102, which notes that the Ruzsa images of [REACHDENSE2](REACHDENSE2.md) were never measured, and the out-of-scope item of [ORBIT_REACH4](ORBIT_REACH4.md) and [ORBIT_REACH5](ORBIT_REACH5.md). Those notes proved Theorem A for lifted Bose–Chowla and Singer images.

**Outcome: answer (a)**, for every affine image of every Ruzsa set.

- **[paper proof] Lemma 1$_R$, the exact mod-$n$ load.** For $x\notin I$, $\psi^{(n)}(x)\in\{(p-5)/2,(p-3)/2\}$, given by an explicit Legendre symbol (§1).
- **[paper proof] Lemma N$_R$, nondegeneracy (the analogue of Lemma D).** The sum condition is a hyperbola $(Y-\lambda)(W-\lambda)=\kappa$ over $\mathbb F_p$. The mixed character sums on it are nondegenerate at **every** nonzero frequency and every site, so there is no exceptional site, unlike Bose's $x^*$. Lemma W$_R$ gives $|S_x(k_2,k_3)|\le4\sqrt p+2$ (§2).
- **[paper proof] Theorem A$_R$.** Let $p\ge5$ be prime, $n=p(p-1)$, and let $I$ be the lift to $[1,n]$ of an affine image $uR+v$ of a Ruzsa set. For every $x\in[1,n]\setminus I$, with $f$ as in ORBIT_REACH4,
$$\big|\psi_I(x)-f(x/n)\,\psi^{(n)}(x)\big|\ \le\ E_R(p):=\tfrac12\Big[(4\sqrt p+2)\,\Lambda+\tfrac{p-3}{n}\Big],\qquad\Lambda=2H^2+3H+\tfrac{\pi^2}{12},\ H=H_{n/2}.$$
  This is $O(\sqrt p\log^2p)$. It gives $\psi_I(x)\ge\frac{p-5}4-E_R(p)$, and that is positive for every prime $p\ge$ 761,922,553 ($\approx7.62\cdot10^8$) [exact computation of the formula, §4].
- **[exact computation]** Three checks:
  - Every affine image at $p=5,7,11,13$ (every primitive root $g$, every unit $u$, every $v$), and every $g$ plus 30 random images at each prime $17\le p\le47$. At every site, brute force, the hyperbola routine and Lemma 1$_R$ agree, and the deviation is $\le E_R(p)$.
  - Lemma W$_R$ at every residue: all $n^2-1$ frequencies for $p\le19$, and up to 588 per residue (all $0<\max|k_i|\le8$ plus 300 random) for $23\le p\le47$.
  - Theorem A$_R$ at every site for $p=101,211,503,1009$ (identity and one random image).
- **Measured vs. proved [exact computation].** The measured deviation is $1.1$–$1.5\sqrt p$, the same order as for Bose and Singer. Whether the $\log^2p$ is real stays **[open]**, as in ORBIT_REACH7.

[Script](orbit_reach8.py) · [Log](orbit_reach8.log)

## Setting

$p$ is an odd prime and $g$ a primitive root mod $p$. Put $n=p(p-1)$ and identify $\mathbb Z_n=\mathbb Z_{p-1}\times\mathbb Z_p$ by CRT. Ruzsa's set is
$$R=R_g=\{r_i:\ r_i\equiv i\ (p-1),\ r_i\equiv g^i\ (p)\},\qquad i\in\mathbb Z_{p-1},$$
which has $p-1$ elements and is Sidon mod $n$ (REACHDENSE2 Lemma 1). The images $uR+v$ with $\gcd(u,n)=1$ are REACHDENSE2's sets $A(h,\lambda,d)$. An image is lifted to $I\subseteq[1,n]$ by $r\mapsto r$ for $r\ne0$ and $0\mapsto n$, which is Sidon in $\mathbb Z$ (REACHDENSE2 Lemma 2). Loads are those of ORBIT_REACH3:
$$\psi_I(x)=\#\{a\in I:\ x+a=b+c,\ b\ne c\in I\},$$
and $\psi^{(n)}$ is the same count mod $n$.

Fix $x\notin I$ and put $z=u^{-1}(x-v)\bmod n$, so $z\notin R$. Write $z_1=z\bmod(p-1)$, $z_2=z\bmod p$, $\lambda=g^{z_1}\in\mathbb F_p^*$ and $\kappa=\lambda(\lambda-z_2)$. A point $r_i$ is determined by $Y=g^i\in\mathbb F_p^*$; write $r(Y)$ for it.

## 1. The curve and the mod-$n$ load [paper proof]

**Lemma H.** $z+r(X)\equiv r(Y)+r(W)\pmod n$ iff $\lambda X=YW$ and $z_2+X=Y+W$ in $\mathbb F_p$. Eliminating $X$, the pairs $(Y,W)$ that occur are those with
$$(Y-\lambda)(W-\lambda)=\kappa,\qquad Y,W\in\mathbb F_p^*,$$
and then $X=YW/\lambda$. Moreover $\kappa=0$ iff $z\in R$.

*Proof.* The mod-$(p-1)$ coordinate of the equation is $z_1+\log X=\log Y+\log W$, i.e. $\lambda X=YW$. The mod-$p$ coordinate is $z_2+X=Y+W$. Substituting $X=YW/\lambda$ gives $YW-\lambda Y-\lambda W+\lambda z_2=0$, i.e. $(Y-\lambda)(W-\lambda)=\lambda^2-\lambda z_2=\kappa$. Finally $\kappa=0$ iff $z_2=\lambda=g^{z_1}$, i.e. $z=r_{z_1}\in R$. $\square$

Let $P_x$ be the set of ordered pairs $(Y,W)$ in Lemma H with $Y\ne W$. As in ORBIT_REACH4 (1), Sidon makes the pair unique for each $a$, so
$$2\psi^{(n)}(x)=|P_x|,\qquad 2\psi_I(x)=\#\{(Y,W)\in P_x:\ x<b_Y+b_W\le x+n\}, \tag{1}$$
where $b_Y$ is the lift of $u\,r(Y)+v$.

**Lemma 1$_R$.** For $x\in[1,n]\setminus I$, writing $\eta$ for the Legendre symbol,
$$\psi^{(n)}(x)=\begin{cases}(p-3)/2,& z_2=0,\\ (p-4-\eta(\kappa))/2,& z_2\ne0.\end{cases}$$

*Proof.* For each $Y\ne\lambda$ there is exactly one $W=\lambda+\kappa/(Y-\lambda)=\lambda(Y-z_2)/(Y-\lambda)$, and $W\ne\lambda$. This gives $p-1$ pairs. Now remove three kinds:
- $Y=0$;
- $W=0$, i.e. $Y=z_2$;
- the diagonal $(Y-\lambda)^2=\kappa$, which has $1+\eta(\kappa)$ solutions.

If $z_2\ne0$, these sets are disjoint: the diagonal at $Y=0$ or $Y=z_2$ would force $W=Y=0$, which is impossible. So $|P_x|=p-1-2-(1+\eta(\kappa))$. If $z_2=0$, then $Y=0$ and $W=0$ are the same point. Also $\kappa=\lambda^2$, and the diagonal is $\{0,2\lambda\}$, so $|P_x|=p-1-2=p-3$. $\square$

So $\psi^{(n)}\ge(p-5)/2$ off $I$. This is the analogue of ORBIT_REACH3 Lemma 1, and the script asserts it at every residue of every image tested.

## 2. Nondegeneracy and the Weil bound [paper proof]

**Frequencies.** Since $\frac1{p(p-1)}=\frac1{p-1}-\frac1p$, for $b\equiv r_i$ we have $e(kb/n)=e(ki/(p-1))\,e(-kg^i/p)$. So for $k\in\mathbb Z_n$ put
$$\chi_k(Y)=e\big(k\log_gY/(p-1)\big),\qquad \psi_k(Y)=e(-kY/p).$$
Here $\chi_k$ is a multiplicative character of $\mathbb F_p^*$, trivial iff $(p-1)\mid k$, and $\psi_k$ is additive, trivial iff $p\mid k$. Both are trivial iff $k\equiv0\pmod n$. For the image, $b=u\,r+v$, so
$$S_x(k_2,k_3):=\sum_{(Y,W)\in P_x}e\Big(\frac{k_2b_Y+k_3b_W}{n}\Big)=e\Big(\frac{(k_2+k_3)v}{n}\Big)\sum_{(Y,W)\in P_x}\chi_{2}(Y)\psi_{2}(Y)\,\chi_{3}(W)\psi_{3}(W),$$
with $\chi_j=\chi_{uk_j}$ and $\psi_j=\psi_{uk_j}$. Since $u$ is a unit, $(\chi_j,\psi_j)$ are both trivial iff $k_j\equiv0$.

Substituting $W=\lambda(Y-z_2)/(Y-\lambda)$, the summand is $\chi_3(\lambda)\psi_3(\lambda)\,F(Y)$ with
$$F(Y)=\chi_2(Y)\,\chi_3(Y-z_2)\,\bar\chi_3(Y-\lambda)\cdot\psi_2(Y)\,\psi_3\Big(\frac{\kappa}{Y-\lambda}\Big).$$

**Lemma N$_R$ (no degeneracy).** Let $T=\{0,z_2,\lambda,\infty\}\subset\mathbb P^1$ and $U=\mathbb P^1\setminus T$. If $(k_2,k_3)\not\equiv(0,0)$, then the rank-one sheaf $\mathcal F=\mathcal L_{\chi_2(Y)\chi_3(Y-z_2)\bar\chi_3(Y-\lambda)}\otimes\mathcal L_{\psi(\,\cdot\,)}$ on $U$, whose trace function is $F$, is geometrically nontrivial. It is tame at $0$ and $z_2$, and its Swan conductor is $\le1$ at $\lambda$ and at $\infty$.

*Proof.* The additive part is $-uk_2Y/p-uk_3\kappa/(p(Y-\lambda))$. It has a simple pole at $\infty$ if $p\nmid k_2$ and a simple pole at $\lambda$ if $p\nmid k_3$, since $\kappa\ne0$ by Lemma H. A pole of order $1<p$ is not of Artin–Schreier form $h^p-h+c$. So if either holds, $\mathcal F$ is wildly ramified there with Swan conductor 1, and in particular nontrivial. Otherwise $\chi_2,\chi_3$ are not both trivial, and $\mathcal F$ is the Kummer sheaf of $Y^{a}(Y-z_2)^{b}(Y-\lambda)^{-b}$ ($\chi_2=\chi^a,\chi_3=\chi^b$ for a generator $\chi$).
- If $z_2\ne0$, the points $0,z_2,\lambda$ are distinct ($z_2\ne\lambda$ as $\kappa\ne0$). So it is ramified at $0$ unless $\chi_2=1$, and at $\lambda$ unless $\chi_3=1$.
- If $z_2=0$, it is the Kummer sheaf of $Y^{a+b}(Y-\lambda)^{-b}$, ramified at $\lambda$ unless $\chi_3=1$, and then at $0$ unless $\chi_2=1$.

Either way it is nontrivial. Kummer sheaves are tame. $\square$

So, unlike Bose (ORBIT_REACH4 Lemma D), no character product on the Ruzsa curve degenerates, at any site.

**Lemma W$_R$.** For $(k_2,k_3)\not\equiv(0,0)$ and every $x\in[1,n]\setminus I$, $|S_x(k_2,k_3)|\le4\sqrt p+2$.

*Proof.* By Grothendieck–Ogg–Shafarevich, $\chi_c(U,\mathcal F)=2-|T|-\sum_{t\in T}\mathrm{Swan}_t\ge-4$. Since $U$ is affine, $H^0_c=0$, and $H^2_c=0$ by Lemma N$_R$. So $\dim H^1_c\le4$, and by Deligne (Weil II) its weights are $\le1$. The Lefschetz trace formula gives $|\sum_{Y\in U(\mathbb F_p)}F(Y)|\le4\sqrt p$. References: N. Katz, *Sommes exponentielles*, Astérisque 79 (1980); the same bound for mixed sums $\sum\chi(f)\psi(g)$ is in F. N. Castro and C. J. Moreno, Proc. AMS 128 (2000).

$U(\mathbb F_p)=\mathbb F_p\setminus\{0,z_2,\lambda\}$. By the proof of Lemma 1$_R$, $P_x$ is $U(\mathbb F_p)$ minus the diagonal, which has at most 2 points. So $|S_x|\le4\sqrt p+2$. (If $z_2=0$, $|T|=3$ and the bound is $3\sqrt p+2$.) $\square$

## 3. Theorem A$_R$ [paper proof]

The proof is ORBIT_REACH7 §1–§3 with $N$ replaced by $n$; only the evenness of $N$ was used there, and $n=p(p-1)$ is even. In detail:
- The lift is a bijection $[1,n]\to\mathbb Z_n$. So by (1), $2\psi_I(x)=\sum_{k\in\mathbb Z_n^2}\hat1_{D_x}(k)S_x(k)$, with $D_x=\{(b,b')\in[1,n]^2:x<b+b'\le x+n\}$.
- The $k=0$ term is $|P_x|\,\#D_x/n^2$. ORBIT_REACH4 (4) is stated for any modulus and gives $|\#D_x-n^2f(x/n)|\le n$, so this term is $f(x/n)|P_x|$ up to $|P_x|/n\le(p-3)/n$.
- ORBIT_REACH7 Lemma F gives $\sum_{k\ne0}|\hat1_{D_x}(k)|\le\Lambda$ with $H=H_{n/2}$. Lemma W$_R$ bounds every $|S_x(k)|$, $k\ne0$, by $4\sqrt p+2$. There is no degenerate set to treat separately.

Dividing by 2 and using $|P_x|=2\psi^{(n)}(x)$ gives Theorem A$_R$. Then $f\ge\frac12$ and Lemma 1$_R$ give
$$\psi_I(x)\ \ge\ \tfrac{p-5}{4}-E_R(p)\qquad(x\in[1,n]\setminus I).$$
Since $H\le\ln(n/2)+\gamma+1/n\le2\ln p$, $E_R(p)\le(16+o(1))\sqrt p\ln^2p$.

**Consequence for (Q) [paper proof].** An admissible Ruzsa target in the sense of REACHDENSE2 has $p-1\ge\lceil4m/5\rceil$ and $n\le M$. It gives $\psi_I(x)\ge m/5-O(\sqrt m\log^2m)$ at every site $x\le n$. So the conclusion of ORBIT_REACH4 §5 extends to Ruzsa images: for large $m$ they give no positive instance of (Q) at sites $x\le n$. Sites $x\in(n,M]$ are not covered, as for Bose and Singer.

## 4. Exact data [exact computation]

From [orbit_reach8.log](orbit_reach8.log). "dev" is $\max_x|\psi_I(x)-f(x/n)\psi^{(n)}(x)|$ over every site $x\in[1,n]\setminus I$.

| $p$ | image | sites | $\min\psi_I$ | $\min\psi_I/p$ | dev | dev$/\sqrt p$ | $E_R(p)$ |
|---:|---|---:|---:|---:|---:|---:|---:|
| 101 | identity ($g=2$) | 10,000 | 18 | 0.1782 | 11.70 | 1.164 | 4,092 |
| 101 | $u=6029,v=34$ | 10,000 | 18 | 0.1782 | 12.99 | 1.292 | 4,092 |
| 211 | identity ($g=2$) | 44,100 | 42 | 0.1991 | 16.30 | 1.122 | 7,710 |
| 211 | $u=13127,v=40226$ | 44,100 | 45 | 0.2133 | 17.85 | 1.229 | 7,710 |
| 503 | identity ($g=5$) | 252,004 | 110 | 0.2187 | 29.37 | 1.310 | 15,660 |
| 503 | $u=165155,v=17566$ | 252,004 | 112 | 0.2227 | 32.60 | 1.453 | 15,660 |
| 1009 | identity ($g=11$) | 1,016,064 | 233 | 0.2309 | 46.49 | 1.464 | 26,990 |
| 1009 | $u=456823,v=236344$ | 1,016,064 | 235 | 0.2329 | 43.26 | 1.362 | 26,990 |

For the exhaustive small primes, the largest deviation over all images is $0.75,1.50,3.00,3.71$ at $p=5,7,11,13$ (320, 1,008, 17,600 and 29,952 images). Over $17\le p\le47$ (36–52 images each) dev$/\sqrt p$ rises from 1.09 to 1.39.

Lemma W$_R$: the largest $|S|/\sqrt p$ over residues off $R$ and the checked frequencies is

| $p$ | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| max over all $g$ | 0.894 | 1.512 | 2.310 | 2.556 | 2.739 | 2.914 | 3.364 | 3.281 | 3.301 | 3.555 | 3.518 | 3.534 | 3.697 |

against the bound $4+2/\sqrt p$ (4.29–4.89). A random affine image gives the same or a smaller value at each $p$.

- At every site of every image tested: the hyperbola routine equals brute force over all triples for $p\le47$; $|P_x|=2\psi^{(n)}$ matches Lemma 1$_R$; $\kappa=0$ exactly on $R$; and dev $\le E_R(p)$.
- Lemma F's $\ell^1$ bound at modulus $n$ is checked by exact 2-D FFT at every $x$ for $p=5,7,11,13$, importing `orbit_reach7.fourier_D` unchanged.
- At these $p$ the bound is vacuous ($E_R(p)>p/4$). The threshold is 761,922,553 ($\approx7.62\cdot10^8$).

## 5. Status

- **[paper proof]** Theorem A$_R$ holds for every affine image of every Ruzsa set, with error $O(\sqrt p\log^2p)$ and no exceptional site.
- **[open]** Three things stay open:
  - whether the $\log^2 p$ is real (measured: $1.1$–$1.5\sqrt p$);
  - sites $x\in(n,M]$, which P8s handles for Bose. **Done in [ORBIT_REACH9](ORBIT_REACH9.md) (P8v):** zero set $n+I$ and $x>X_{\max}$, and Theorem A$'_R$ with error $(4\sqrt p+2)\Lambda/4+(p-3)w/(4n^2)$ elsewhere on $(n,2n]$;
  - general Sidon $I$, and the full chain.

## Reproduce

From this directory:

```sh
python3 -B orbit_reach8.py > /tmp/orbit_reach8.log
cmp /tmp/orbit_reach8.log orbit_reach8.log
```

- Runtime: 4:21 wall time, single process, on a shared 4-core host.
- Assertions must be enabled; the script refuses `-O`.
- It imports `orbit_reach7` (`harm`, `harm_upper`, `lam`, `fourier_D`) and `orbit_reach4` (`f`) unchanged. The randomness is seeded.
