# The error order in Theorem A: $\sqrt q\,\log^2 q$ (Erdős #530, P8t)

This follows up [ORBIT_REACH4](ORBIT_REACH4.md) §5, which left the true error order of Theorem A **[open]**. Theorem A proved $q^{3/4}\log q$ for lifted Bose–Chowla targets, while the measured deviation was $1.0$–$1.6\sqrt q$.

**Outcome: answer (a).** The $K$-box smoothing of ORBIT_REACH4 §3 is the only place the square root is lost. Expanding the indicator of the whole summation region in a 2-D Fourier series, instead of tiling it by boxes, gives an $\ell^1$ norm of only $O(\log^2 N)$. So:

- **[paper proof] Theorem A′.** Let $q$ be an odd prime, $N=q^2-1$, and $I$ the lift to $[1,N]$ of an affine image $c\cdot\mathcal B+v$ of the Bose–Chowla set. For every $x\in[1,N]\setminus I$, with $u=x/N$,
$$\big|\psi_I(x)-f(u)\,\psi^{(N)}(x)\big|\ \le\ E'(q):=\tfrac12\Big[(4\sqrt q+3)\,\Lambda(q)+1+\tfrac1{q+1}\Big],\qquad \Lambda(q)=2H^2+3H+\tfrac{\pi^2}{12},$$
  where $H=H_{N/2}$ is the harmonic number. Since $H\le 2\ln q+\gamma$, this is $E'(q)\le 16\sqrt q\,\ln^2q\,(1+o(1))=O(\sqrt q\log^2q)$.
- **Corollary [paper proof].** $\psi_I(x)\ge\frac{q-3}4-E'(q)>0$ at every $x\in[1,N]\setminus I$ for every prime $q\ge761{,}939{,}646\approx7.62\cdot10^8$. ORBIT_REACH4 needed $q\ge1.313\cdot10^{11}$. The threshold is the least integer with $\frac{q-3}{4}>E'(q)$, computed exactly from the formula, with $H$ replaced by its upper bound $\ln(N/2)+\gamma+1/N$ [exact computation].
- **[exact computation]** Three checks:
  - Lemma F's $\ell^1$ bound holds at every $x\in[1,N]$ for $q=7,11,13,19,23,31$ (exact 2-D FFT), as does its pointwise coefficient bound.
  - The Lemma D frequencies contribute $\le1$.
  - $E'(q)$ bounds the exact deviation at every site for $q=101,211,503,1009$, on the identity and one random affine image each.

So the true order is $\sqrt q$ up to at most $\log^2q$. The deviations measured at $q\le 2003$ ($1.0$–$1.6\sqrt q$) leave open only whether the logarithms are real **[open]**.

[Script](orbit_reach7.py) · [Log](orbit_reach7.log)

## 1. Setting

Notation is that of ORBIT_REACH4. By (1) there, $2\psi_I(x)=\#\{(g,h)\in P_x:(b_g,b_h)\in D_x\}$, where
$$D_x=\{(b,b')\in[1,N]^2:\ x<b+b'\le x+N\}=T_{x+N}\setminus T_x,\qquad T_y=\{(b,b')\in[1,N]^2:\ b+b'\le y\}.$$
Identify $[1,N]$ with $\mathbb Z_N$ via $b\mapsto b\bmod N$, and put $\hat1_D(k)=N^{-2}\sum_{(b,b')\in D}e(-(k_2b+k_3b')/N)$. Then exactly
$$2\psi_I(x)=\sum_{k\in\mathbb Z_N^2}\hat1_{D_x}(k)\,S_x(k),$$
with $S_x$ the character sum of ORBIT_REACH4 §2. The $k=0$ term is $|P_x|\,\#D_x/N^2$.

## 2. Lemma F: the $\ell^1$ norm of a triangle [paper proof]

Let $h(k)=1/(2\|k/N\|)$ for $k\not\equiv0$.
- For an interval $M$ of integers, $\big|\sum_{b\in M}e(-kb/N)\big|\le1/|\sin(\pi k/N)|\le h(k)$.
- $|1-e(-k/N)|=2|\sin(\pi k/N)|\ge4\|k/N\|$.
- Since $N$ is even, $\sum_{k\not\equiv0}h(k)=\frac N2\big(2H_{N/2}-\frac2N\big)\le NH$ and $\sum_{k\not\equiv0}h(k)^2\le\frac{N^2}{4}\cdot2\zeta(2)=\frac{\pi^2N^2}{12}$.

**Lemma F.** For every integer $y$, $\sum_{k\ne0}|\hat1_{T_y}(k)|\le H^2+\tfrac32H+\tfrac{\pi^2}{24}$. Hence $\sum_{k\ne0}|\hat1_{D_x}(k)|\le\Lambda(q)$.

*Proof.* Put $m_b=\min(N,\max(0,y-b))$, $\omega=e(-k_3/N)$ and $M=\{b\in[1,N]:y-N<b<y\}$, an interval. Then $m_b=N$ or $0$ off $M$, and $m_b=y-b$ on $M$.

For $k_3\not\equiv0$, sum the inner geometric series:
$$N^2\hat1_{T_y}(k)=\sum_b e(-k_2b/N)\,\frac{\omega(1-\omega^{m_b})}{1-\omega}=\frac{\omega}{1-\omega}\Big[\sum_{b\in M}e(-k_2b/N)-\omega^{y}\sum_{b\in M}e(-(k_2-k_3)b/N)\Big],$$
using $\omega^N=1$ and $\sum_{b=1}^Ne(-k_2b/N)=N[k_2\equiv0]$. With $g(k)=h(k)$ for $k\not\equiv0$ and $g(0)=|M|\le N$, this gives
$$|\hat1_{T_y}(k)|\le\frac{h(k_3)}{2N^2}\big(g(k_2)+g(k_2-k_3)\big).$$
Summing over $k_2$ and then over $k_3\not\equiv0$ gives at most $N^{-2}\cdot NH\cdot(N+NH)=H+H^2$.

For $k_3\equiv0\not\equiv k_2$, $T_y$ is symmetric, so $\hat1(k_2,0)=\hat1(0,k_2)$, which is at most $\frac{h(k_2)}{2N^2}(N+h(k_2))$. These terms sum to at most $\frac H2+\frac{\pi^2}{24}$.

Finally $1_{D_x}=1_{T_{x+N}}-1_{T_x}$. $\square$

The log shows the exact $\max_x\sum_{k\ne0}|\hat1_{D_x}|$ is $0.203$–$0.205\,\Lambda(q)$ for $q\le31$, $0.48$–$0.55\ln^2N$. So the constant in $E'$ is loose by about $5$. Most of that comes from $|\sin\pi\theta|\ge2\|\theta\|$; a sharper constant is not pursued here.

**Lemma D frequencies.** At the single site $x^*$ of Lemma D (ORBIT_REACH4), the $q$ frequencies $k=(-a_j,a_j)$ with $a_j=(q-1)j$ have $|S|=|P_x|$. We have $h(a_j)=1/(2\|j/(q+1)\|)$ and $\sum_jh(a_j)^2\le\frac{\pi^2(q+1)^2}{12}$. Also $j\mapsto2j\bmod(q+1)$ is at most 2-to-1, so $\sum h(2a_j)^2\le\frac{\pi^2(q+1)^2}{6}$ over $j\ne\frac{q+1}2$. At $j=\frac{q+1}2$ we have $h=1$ and $g(-2a_j)\le N$.

Apply the coefficient bound and Cauchy–Schwarz, then double for $D$:
$$(q-1)\sum_j|\hat1_{D_x}(-a_j,a_j)|\le\frac{(1+\sqrt2)\pi^2}{12(q-1)}+\frac{(q-1)(N+1)}{N^2}<1\quad(q\ge7).$$
The log measures at most $0.097$.

## 3. Proof of Theorem A′ [paper proof]

Subtract the $k=0$ term from §1. Apply Lemma W (ORBIT_REACH4: $|S_x(k)|\le4\sqrt q+3$ off the Lemma D frequencies), Lemma F, and the Lemma D bound above:
$$\Big|2\psi_I(x)-|P_x|\frac{\#D_x}{N^2}\Big|\le(4\sqrt q+3)\Lambda(q)+1.$$
By (4) of ORBIT_REACH4, $|\#D_x-N^2f(u)|\le N$, and $|P_x|=2\psi^{(N)}(x)\le q-1$. So
$$\big||P_x|\#D_x/N^2-2f(u)\psi^{(N)}(x)\big|\le(q-1)/N=1/(q+1).$$
Halve the sum of the two bounds. $\square$

*Monotonicity for the corollary.* Write $\bar H(q)=\ln\frac{q^2-1}{2}+\gamma+\frac1{q^2-1}$. Then $E'(q)/q$ is a positive combination of $\bar H^i/\sqrt q$ and $\bar H^i/q$ ($i\le2$). Since $\bar H'(q)\approx2/q$, $\frac{d}{dq}\big(\bar H^2/\sqrt q\big)<0$ once $\bar H>8$, i.e. for $q\ge100$. The other terms decrease too. So $\frac{q-3}{4}-E'(q)$ stays positive past the threshold. The script also asserts the decrease on a 4,000-point grid in $[100,10^{14}]$.

## 4. Numbers [exact computation]

From [orbit_reach7.log](orbit_reach7.log). "dev" is $\max_x|\psi_I(x)-f(x/N)\psi^{(N)}(x)|$ over all sites off $I$ (`orbit_reach4.loads`, imported unchanged).

| $q$ | image | dev | dev$/\sqrt q$ | $E'(q)$ | $E(q)$ (ORBIT_REACH4) |
|---:|---|---:|---:|---:|---:|
| 101 | identity | 10.16 | 1.011 | 4,197 | 2,825 |
| 101 | $c=7639,v=9181$ | 10.53 | 1.048 | 4,197 | 2,825 |
| 211 | identity | 14.97 | 1.030 | 7,846 | 5,141 |
| 211 | $c=19771,v=36333$ | 18.37 | 1.264 | 7,846 | 5,141 |
| 503 | identity | 30.47 | 1.359 | 15,836 | 10,170 |
| 503 | $c=228019,v=29366$ | 26.81 | 1.196 | 15,836 | 10,170 |
| 1009 | identity | 50.77 | 1.598 | 27,203 | 17,311 |
| 1009 | $c=540517,v=240197$ | 37.56 | 1.182 | 27,203 | 17,311 |

- $E'(q)$ exceeds $E(q)$ up to $q=10^6$ ($E'/E=1.16$ there), because of the constants. It is smaller from $10^7$ on: $E'/E=0.785$ at $10^7$, $0.324$ at $10^9$, $0.077$ at $10^{12}$.
- $E'(q)/(\sqrt q\ln^2q)$ decreases from $17.9$ at $q=10^3$ to $16.4$ at $10^{12}$.
- Both bounds are vacuous at the $L=6$ Bose prime $q=1{,}679{,}609$ of ORBIT_REACH3, below the new threshold $7.62\cdot10^8$.

## 5. Status

- **[paper proof]** For Bose–Chowla targets (every affine image, lifted to $[1,N]$): $\psi_I(x)=f(x/N)\psi^{(N)}(x)+O(\sqrt q\log^2q)$ at every $x\in[1,N]\setminus I$. So the "$\sqrt q$ or $q^{3/4}$" question of ORBIT_REACH4 §5 is settled in favour of $\sqrt q$ up to $\log^2q$.
- **[open]** Two things stay open:
  - whether the $\log^2q$ is real: the measured dev$/\sqrt q$ grows slowly ($1.0\to1.6$ for $q\le2003$), consistent with $\sqrt{\log q}$ or a constant;
  - a sharp constant in Lemma F (the exact $\ell^1$ norm is about $0.2\Lambda$).
- Out of scope, as in the task: Singer targets (P8r), sites $x\in(N,2N)$ (P8s), general Sidon $I$. Lemma F applies verbatim to any region that is a difference of two triangles $T_y$, so it should carry over to P8s's range.

## Reproduce

From this directory:

```sh
python3 -IB orbit_reach7.py | cmp - orbit_reach7.log
```

- Runtime: 1:31 wall time and 245 MB peak RSS on a shared 4-core host.
- Assertions must be enabled.
- It imports `orbit_reach4` (`loads`, `E`, `random_image`) unchanged, which in turn imports `orbit_reach3`. The randomness is seeded.
