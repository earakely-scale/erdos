# Lifted Ruzsa loads at sites $x\in(n,2n]$ (Erdős #530, P8v)

This follows up [ORBIT_REACH8](ORBIT_REACH8.md) §5, second [open] item. Theorem A$_R$ there covers lifted Ruzsa images $I\subseteq[1,n]$, $n=p(p-1)$, at sites $x\in[1,n]\setminus I$. [ORBIT_REACH6](ORBIT_REACH6.md) did the range $(N,2N]$ for Bose–Chowla. This note does the Ruzsa analogue.

**Outcome: answer (a)**, for every affine image of every Ruzsa set. As for Bose, the proof carries over except on the $p-1$ sites $n+I$, where Theorem A$_R$ is *false*.

- **The step of ORBIT_REACH8 that fails off $[1,n]$.** Lemma H's $\kappa\ne0$ (hence Lemma 1$_R$ and the pole at $\lambda$ in Lemma N$_R$) needs the residue $z$ of $x$ to be off $R$. On $[1,n]$ this is $x\notin I$. On $(n,2n]$ the residue is that of $x-n$, which can lie in $I$ while $x$ does not. Then $\kappa=0$ and the hyperbola splits into the two lines $Y=\lambda$, $W=\lambda$.
- **[paper proof] Lemma Z$_R$ (zero set).** Let $b_{(1)}<\dots<b_{(p-1)}$ be the points of $I$ and $X_{\max}=b_{(p-1)}+b_{(p-2)}-b_{(1)}$. For $p\ge5$:
  - (i) $\psi_I(x)=0$ for every $x\in n+I$, although $\psi^{(n)}(x)=p-2$ there;
  - (ii) $\psi_I(x)=0$ for every $x>X_{\max}$, and $X_{\max}\le2n-3$;
  - (iii) $\psi_I(X_{\max})\ge1$.
- **[paper proof] Theorem A$'_R$.** Let $x\in(n,2n]$ with $x-n\notin I$, and put $w=2n-x$, $\varepsilon=w/n$ and $f(u)=(2-u)^2/2$ on $[1,2]$ (the $f$ of ORBIT_REACH4). Then
$$\big|\psi_I(x)-f(x/n)\,\psi^{(n)}(x)\big|\ \le\ E'_R(p,w):=\frac{(4\sqrt p+2)\,\Lambda}{4}+\frac{(p-3)\,w}{4n^2},$$
  with $\Lambda=2H^2+3H+\pi^2/12$ and $H=H_{n/2}$ as in ORBIT_REACH8. This is about half of $E_R(p)$: on $(n,2n]$ the region $D_x$ is the complement of one triangle, not a difference of two. Consequently
$$\psi_I(x)\ \ge\ L_p(\varepsilon):=\varepsilon^2\,\frac{p-5}{4}-\varepsilon\,\frac{p-3}{4n}-\frac{(4\sqrt p+2)\Lambda}{4}. \tag{$\ast$}$$
- **[paper proof] Corollary (θ form).** Let $\varepsilon_0(p)$ be the positive root of $L_p$. Then $\varepsilon_0=(2+o(1))\sqrt{\Lambda/\sqrt p}=O(p^{-1/4}\log p)$. For $0\le\theta<1-\varepsilon_0(p)$, every $x\in(n,n+\theta n]\setminus(n+I)$ has $\psi_I(x)\ge L_p(1-\theta)>0$.
  - $L_p(1)>0$, so $\theta_{\max}=1-\varepsilon_0>0$, for every $p\ge134{,}364{,}677$ ($\approx1.34\cdot10^8$) [exact computation of $(\ast)$]. This is below ORBIT_REACH8's $[1,n]$ threshold $7.62\cdot10^8$.
  - Sample values are $\theta_{\max}=0.582$ at $p=10^{10}$, $0.842$ at $10^{12}$, $0.942$ at $10^{14}$, $0.979$ at $10^{16}$ and $0.997$ at $10^{20}$.
- **[exact computation]** Lemma Z$_R$, Lemma 1$_R$ at the residue of $x$, Theorem A$'_R$ and $(\ast)$ are asserted at **every** site of $(n,2n]$:
  - for every affine image at $p=5,7,11,13$ (320, 1,008, 17,600 and 29,952 images: all $g$, all units $u$, all $v$), with brute force over all triples;
  - for every $g$ plus 30 random images at each prime $17\le p\le47$, with brute force;
  - for the identity and one random image at $p=101,211,503,1009$, with the hyperbola routine.
  
  The measured deviation is $0.57$–$1.0\sqrt p$ at $p\ge101$. The first zero off $n+I$ is at $\varepsilon\sqrt p\approx3.1$–$6.0$, as in ORBIT_REACH6.
- **(c) does not arise.** No image class fails: the bound covers every $g$, every unit $u$, every $v$ and both residue types ($z_2=0$ or not).

[Script](orbit_reach9.py) · [Log](orbit_reach9.log)

## 1. Setting and the counting formula

Notation is that of ORBIT_REACH8. $\psi_I(x)$ is the number of $a\in I$ with $x+a=b+c$, $b\ne c\in I$, and $\psi^{(n)}$ is the same count mod $n$. For $x\in(n,2n]$ the residue is $z=u^{-1}(x-n-v)\bmod n$, read off the lift of $x-n\in(0,n]$.

The derivation of ORBIT_REACH8 (1) uses only that the lift $[1,n]\to\mathbb Z_n$ is a bijection, and that a Sidon pair is unique for each $a$. So for every $x$ with $z\notin R$,
$$2\psi^{(n)}(x)=|P_x|,\qquad 2\psi_I(x)=\#\{(Y,W)\in P_x:\ x<b_Y+b_W\le x+n\}. \tag{1}$$
For $x>n$ the upper constraint is void, since $b_Y+b_W\le2n-1<x+n$. Hence $D_x=\{(b,b')\in[1,n]^2:b+b'>x\}=[1,n]^2\setminus T_x$, with $T_y$ as in ORBIT_REACH7.

## 2. Lemma Z$_R$ [paper proof]

**(i)** Let $x=n+a_0$ with $a_0\in I$, so $z\in R$, say $z=r(\lambda)$, and $\kappa=0$ by Lemma H. Then the mod-$n$ equation is $(Y-\lambda)(W-\lambda)=0$: one of $b,c$ is the residue of $a_0$ and the other is the residue of $a$. Each $a\ne a_0$ gives the two ordered pairs with $\{Y,W\}=\{\lambda,Y_a\}$, and $a=a_0$ would need $b=c$. So $\psi^{(n)}(x)=p-2$. Since the lift is a bijection, the integers are $\{b,c\}=\{a_0,a\}$, so $b+c-a=a_0=x-n\ne x$. No representation lands at $x$, and $\psi_I(x)=0$.

**(ii)/(iii)** $b+c-a\le b_{(p-1)}+b_{(p-2)}-b_{(1)}=X_{\max}$, with equality for the top pair and the bottom point. These are three distinct points because $|I|=p-1\ge4$. Also $X_{\max}\le n+(n-1)-1$, and equality needs $n,n-1,1\in I$. Then the ordered pairs $(n,n-1)$ and $(1,n)$ both have difference $1\pmod n$, against Sidon mod $n$. So $X_{\max}\le2n-3$. $\square$

At $p=5$ and $p=7$, 120 of 320 and 108 of 1,008 images have $X_{\max}\le n$, so no site of $(n,2n]$ is reached at all; the script checks (iii) there by brute force. From $p=11$ on, every tested image has $X_{\max}>n$. The bound $2n-3$ is attained at $p=5,7,13$ (log: $\min(2n-X_{\max})=3$).

## 3. Theorem A$'_R$ [paper proof]

Fix $x\in(n,2n]$ with $x-n\notin I$, so $z\notin R$ and $\kappa\ne0$. Then Lemma H, Lemma 1$_R$, Lemma N$_R$ and Lemma W$_R$ of ORBIT_REACH8 apply verbatim at $z$; they depend only on the residue. In particular $|P_x|=2\psi^{(n)}(x)\le p-3$ and $|S_x(k)|\le4\sqrt p+2$ for $k\ne0$.

- **Fourier.** As in ORBIT_REACH8 §3, $2\psi_I(x)=\sum_k\hat1_{D_x}(k)S_x(k)$. The full square has $\hat1_{[1,n]^2}(k)=0$ for $k\ne0$, so $\hat1_{D_x}(k)=-\hat1_{T_x}(k)$ there. The first statement of ORBIT_REACH7 Lemma F (for every integer $y$, $\sum_{k\ne0}|\hat1_{T_y}(k)|\le H^2+\frac32H+\frac{\pi^2}{24}=\Lambda/2$; only $n$ even is used) gives
$$\Big|2\psi_I(x)-|P_x|\frac{\#D_x}{n^2}\Big|\le(4\sqrt p+2)\,\frac{\Lambda}{2}.$$
- **Area.** $\#D_x=\sum_{s=x+1}^{2n}(2n+1-s)=w(w+1)/2$ and $n^2f(x/n)=w^2/2$, so $|\#D_x-n^2f|=w/2$. Hence $\big||P_x|\#D_x/n^2-2f\psi^{(n)}\big|\le(p-3)w/(2n^2)$.

Halve the sum of the two bounds. $\square$

**Proof of $(\ast)$.** $f=\varepsilon^2/2$, $\psi^{(n)}\ge(p-5)/2$ (Lemma 1$_R$), and $w=\varepsilon n$ in $E'_R$.

**θ form.** $L_p$ is a quadratic in $\varepsilon$ with positive leading coefficient $a=(p-5)/4$, linear coefficient $-b=-(p-3)/(4n)$ and constant $-c=-(4\sqrt p+2)\Lambda/4$. It is increasing for $\varepsilon\ge b/(2a)$, and $b/(2a)<\varepsilon_0$. So $\min_{\varepsilon\in[1-\theta,1]}L_p=L_p(1-\theta)>0$ when $1-\theta>\varepsilon_0$. The root is $\varepsilon_0=(b+\sqrt{b^2+4ac})/(2a)\sim\sqrt{c/a}\sim2\sqrt{\Lambda/\sqrt p}$; the log shows the ratio $2.0000$. Since $H\le2\ln p$, $\varepsilon_0=O(p^{-1/4}\log p)$. $\square$

## 4. Exact data [exact computation]

From [orbit_reach9.log](orbit_reach9.log), at every site of $(n,2n]$. "dev" is $\max|\psi_I-f\psi^{(n)}|$ over sites off $n+I$. "first 0" is the smallest $x$ off $n+I$ with $\psi_I(x)=0$.

| $p$ | image | $X_{\max}/n$ | dev | dev$/\sqrt p$ | $E'_R(p,n)$ | first 0 at $x/n$ ($\varepsilon\sqrt p$) | $\min\psi_I$ on $(n,1.5n]$ vs $\frac{p-5}{16}$ |
|---:|---|---:|---:|---:|---:|---|---|
| 101 | identity ($g=2$) | 1.9685 | 8.89 | 0.884 | 2,046 | 1.6905 (3.11) | 4 vs 6.0 |
| 101 | $u=7001,v=9512$ | 1.9310 | 5.77 | 0.574 | 2,046 | 1.5388 (4.63) | 1 vs 6.0 |
| 211 | identity ($g=2$) | 1.9922 | 11.55 | 0.795 | 3,855 | 1.6486 (5.10) | 7 vs 12.9 |
| 211 | $u=41621,v=1285$ | 1.9932 | 9.86 | 0.678 | 3,855 | 1.6650 (4.87) | 7 vs 12.9 |
| 503 | identity ($g=5$) | 1.9964 | 18.90 | 0.843 | 7,830 | 1.7552 (5.49) | 16 vs 31.1 |
| 503 | $u=126795,v=37447$ | 1.9905 | 15.81 | 0.705 | 7,830 | 1.7578 (5.43) | 22 vs 31.1 |
| 1009 | identity ($g=11$) | 1.9950 | 24.63 | 0.775 | 13,495 | 1.8180 (5.78) | 49 vs 62.8 |
| 1009 | $u=688759,v=461737$ | 1.9958 | 31.72 | 0.999 | 13,495 | 1.8098 (6.04) | 42 vs 62.8 |

For the exhaustive small primes the largest deviation over all images is $0.99,1.42,2.55,2.89$ at $p=5,7,11,13$. Over $17\le p\le47$ (36–52 images each), dev$/\sqrt p$ is $0.71$–$0.92$. The log also lists $\min\psi_I$ on $(n,n+\theta n]$ for $\theta=0.25,0.5,0.75,0.9$.

At every site the script asserts:
- the hyperbola routine equals brute force (all images for $p\le47$); $\kappa=0$ exactly on $R$;
- $\psi_I=0$ on $n+I$, with $\psi^{(n)}=p-2$ there (brute force); $\psi_I=0$ beyond $X_{\max}$; $\psi_I(X_{\max})\ge1$; $X_{\max}\le2n-3$;
- $|P_x|=2\psi^{(n)}$ from Lemma 1$_R$ off $n+I$; dev $\le E'_R(p,w)\le E_R(p)$; and $\psi_I\ge L_p(\varepsilon)$.

The half Lemma F bound $\sum_{k\ne0}|\hat1_{D_x}|\le\Lambda/2$, and $\#D_x=w(w+1)/2$, are checked by exact 2-D FFT at every $x\in(n,2n]$ for $p=5,7,11,13$, importing `orbit_reach7.fourier_D` unchanged. The measured maxima are $0.31$–$0.28\,\Lambda/2$.

As on $[1,n]$, the proved bound is vacuous at computable $p$.

## 5. Status and what stays open

- **[paper proof]** Up to $O(\sqrt p\log^2p)$, the load on $(n,2n]$ is $\frac{(2-x/n)^2}{2}\psi^{(n)}(x)$, except on $n+I$, where it is $0$. For $p\ge1.34\cdot10^8$ it is positive on $(n,n+\theta n]\setminus(n+I)$ for every $\theta<1-\varepsilon_0(p)$.
- For a program needing positive loads at every site up to some $M>n$, the $p-1$ zeros on $n+I$ (Lemma Z$_R$ (i)) are unconditional, as for Bose (ORBIT_REACH6). No improvement of the error removes them.
- Sites $x>2n$ need nothing: $\psi_I=0$ there by Lemma Z$_R$ (ii).
- **[open]** Two things stay open:
  - whether the $\log^2p$ is real (measured here: at most $1.0\sqrt p$);
  - the exact last positive site. Measured, the first zero off $n+I$ is at $\varepsilon\sqrt p\in[3.1,6.0]$, while $(\ast)$ only reaches $\varepsilon\gtrsim2\sqrt{\Lambda/\sqrt p}$.
  - Follow-up: [ORBIT_REACH10](ORBIT_REACH10.md) (P8w) computes the exact first zero for more images and primes, and names the step that blocks a proof.
- Out of scope, as in the task: whether the $\log^2p$ is real (ORBIT_REACH8 §5 item 1), general Sidon $I$, and the exact last positive site for Bose (ORBIT_REACH6 §5).

## Reproduce

From this directory:

```sh
python3 -B orbit_reach9.py > /tmp/orbit_reach9.log
cmp /tmp/orbit_reach9.log orbit_reach9.log
```

- Runtime: about 1.5–2.5 min wall time on the shared 4-core host, single process. The $p=13$ exhaustive pass and the $p=1009$ routine (about 21 s per image) dominate. Timings go to stderr only.
- Assertions must be enabled; the script refuses `-O`.
- It imports `orbit_reach8` (`Ruzsa`, `prim_roots`, `lift`, `lemma1`, `random_image`, `ER`), `orbit_reach7` (`harm`, `harm_upper`, `lam`, `fourier_D`) and `orbit_reach4` (`f`) unchanged. The randomness is seeded (`random.Random(8537)`).
