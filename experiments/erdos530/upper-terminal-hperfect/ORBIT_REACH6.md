# Theorem A beyond the lift: Bose–Chowla loads at sites $x\in(N,2N]$ (Erdős #530, P8s)

This follows up [ORBIT_REACH4](ORBIT_REACH4.md) §5, second [open] item. Theorem A there covers lifted Bose–Chowla targets $I\subseteq[1,N]$, $N=q^2-1$, at sites $x\in[1,N]\setminus I$; the sites beyond $N$ were not written out.

**Outcome: answer (a), with one correction to "the same proof applies".** On $(N,2N]$ the proof carries over everywhere except on the $q$ sites $N+I$, where Theorem A is *false*: $\psi_I=0$ but $f\psi^{(N)}=f\,(q-1)>0$. Lemma 1 of ORBIT_REACH3 is stated for residues off $I$, and on $(N,2N]$ the residue of $x$ can lie in $I$ while $x$ itself does not. That is the only step that fails.

- **[paper proof] Lemma Z (zero set).** Let $b_{(1)}<\dots<b_{(q)}$ be the points of $I$ and $X_{\max}=b_{(q)}+b_{(q-1)}-b_{(1)}<2N$. Then:
  - (i) $\psi_I(x)=0$ for every $x\in N+I$, although $\psi^{(N)}(x)=q-1$ there;
  - (ii) $\psi_I(x)=0$ for every $x>X_{\max}$, in particular for all $x\ge2N-2$, since $X_{\max}\le2N-3$;
  - (iii) $\psi_I(X_{\max})\ge1$.
- **[paper proof] Theorem A′.** Let $x\in(N,2N]$ with $x-N\notin I$. Put $w=2N-x$, $\varepsilon=w/N=2-x/N$ and $f(u)=(2-u)^2/2$ on $[1,2]$. Then
$$\big|\psi_I(x)-f(x/N)\,\psi^{(N)}(x)\big|\le E'(q,w):=\min_{K\ge1}\Big[\frac{(q-1)\,w\,\lceil w/K\rceil}{4N^2}+\frac{K\beta(q)}2\Big]\le E(q),$$
  where $\beta$ and $E$ are those of ORBIT_REACH4 (3), (5). Consequently
$$\psi_I(x)\ \ge\ \Lambda_q(\varepsilon):=\varepsilon^2\,\frac{q-3}{4}-\varepsilon\sqrt{\frac{(q-1)\beta(q)}{2}}-\frac{\beta(q)}2-\frac14. \tag{$\ast$}$$
- **[paper proof] Corollary (θ form).** Let $\varepsilon_0(q)$ be the positive root of $\Lambda_q$. Then $\varepsilon_0(q)=(2+\sqrt2+o(1))\sqrt{\beta/q}=O(q^{-1/4}\log q)$. For $0\le\theta<1-\varepsilon_0(q)$ and every $x\in(N,N+\theta N]\setminus(N+I)$,
$$\psi_I(x)\ \ge\ \Lambda_q(1-\theta)\ >\ 0 .$$
  - At $\theta\to0$ this is $\Lambda_q(1)=\tfrac{q-3}4-\sqrt{(q-1)\beta/2}-\tfrac\beta2-\tfrac14=\tfrac q4-O(q^{3/4}\log q)$. Since $f(1)=\tfrac12$ from both sides, this matches Theorem A as $u\to1$; the bound then falls like $(1-\theta)^2\tfrac{q-3}4$ as $f$ falls to $0$ at $2$.
  - $\theta_{\max}(q)=1-\varepsilon_0(q)$ first becomes positive at $q\ge1.194\cdot10^{10}$ [exact computation of $(\ast)$]. Sample values are $\theta_{\max}=0.609$ at $q=10^{12}$, $0.856$ at $10^{14}$, $0.948$ at $10^{16}$ and $0.9936$ at $10^{20}$.
- **[exact computation]** Theorem A′, (4′), Lemma Z and $(\ast)$ are asserted at **every** site $x\in(N,2N]$ for $q=101,211,503,1009,2003$, on the identity and on a seeded random affine image of each. The measured deviation is $0.77$–$1.12\sqrt q$, the same order as on $[1,N]$. Zeros off $N+I$ do occur near $2N$: the first is at $\varepsilon\sqrt q\approx3$–$7$, as $\psi\approx\varepsilon^2q/4$ against $\sqrt q$-size fluctuations predicts.

[Script](orbit_reach6.py) · [Log](orbit_reach6.log)

## 1. Setting and the counting formula

Notation is that of ORBIT_REACH4. $\psi_I(x)$ is the number of pairs $\{b<b'\}\subseteq I$ and $a\in I$ with $b+b'-a=x$, and $\psi^{(N)}(x)$ is the same count mod $N$; it depends only on $z\equiv x\pmod N$. For $x\in(N,2N]$ take $z=x-N\in(0,N]$, read as a residue.

Write $P_x$ for the ordered pair set $P_z$ of ORBIT_REACH4 at residue $z$. The derivation of (1) there uses nothing about $x\le N$: a pair $(g,h)\in P_x$ gives the integer point $a=b_g+b_h-x$, which is the image point of $t+\gamma$ iff $1\le a\le N$, and Sidon makes this unique. So for every $x$
$$\psi_I(x)=\tfrac12\,\#\{(g,h)\in P_x:\ x<b_g+b_h\le x+N\}, \tag{1}$$
and for $x>N$ the upper constraint is void, since $b_g+b_h\le2N-1<x+N$.

## 2. Lemma Z [paper proof]

**(i)** Let $z=x-N\in I$ (as a residue), i.e. $t^{z'}=t+\gamma_0$ for the preimage $z'$ of $z$ under the affine map. The defining equation $(t+g)(t+h)=(t+\gamma_0)(t+\gamma)$ forces $\{g,h\}=\{\gamma_0,\gamma\}$ by the Sidon property (unique factorisation of sums mod $N$). So $P_x$ consists only of the $2(q-1)$ trivial pairs, and $\psi^{(N)}(x)=q-1$. In each trivial pair one of $b_g,b_h$ equals the image point $a$ of $t+\gamma$, so the integer value is $b+b'-a=b_{\gamma_0}=x-N\ne x$. No representation lands at $x$, so $\psi_I(x)=0$.

**(ii)/(iii)** $b+b'-a\le b_{(q)}+b_{(q-1)}-b_{(1)}=X_{\max}$, with equality for the top pair and the bottom point. The three are distinct because $q\ge3$. Also $X_{\max}\le N+(N-1)-1=2N-2$, and equality is impossible: it needs $N,N-1,1\in I$, and then $N-(N-1)=1\equiv1-N\pmod N$ repeats a difference, against Sidon mod $N$. So $X_{\max}\le2N-3$. $\square$

So on $(N,2N]$ a pointwise lower bound must exclude $N+I$ ($q$ sites) and the end segment $(X_{\max},2N]$. At the measured $q$ the end segment has length $2N-X_{\max}\le0.03N$ (log).

## 3. Theorem A′ [paper proof]

**Lattice area (4′).** For $x\in(N,2N]$, $\#D_x=\#\{(b,b')\in[1,N]^2:x<b+b'\le x+N\}=\sum_{s=x+1}^{2N}(2N+1-s)=w(w+1)/2$. With $N^2f(x/N)=w^2/2$,
$$\big|\#D_x-N^2f(x/N)\big|=w/2\le N/2. \tag{4$'$}$$

**Window.** For $b\in[1,N]$ the admissible $b'$ form $W(b)=[x-b+1,\,N]$. This is empty for $b\le x-N$, and otherwise $|W(b)|=b-(x-N)$: only the lower endpoint moves, by exactly 1 per step.

**Box step.** Cut only the live range $b\in(x-N,N]$, of length $w$, into $K$ consecutive intervals $I_i$ of lengths $\ell_i\le\lceil w/K\rceil$. Let $J_i^-=W(\min I_i)$ and $J_i^+=W(\max I_i)$, both intervals in $[1,N]$, with $J_i^-\subseteq W(b)\subseteq J_i^+$ for $b\in I_i$. Since $|W(b)|$ is linear in $b$ with slope 1,
$$\sum_{b\in I_i}|W(b)|=\ell_i|J_i^-|+\tfrac{\ell_i(\ell_i-1)}2,\qquad \ell_i|J_i^+|=\ell_i|J_i^-|+\ell_i(\ell_i-1).$$
So $\big|\ell_i|J_i^\pm|-\sum_{b\in I_i}|W(b)|\big|\le\ell_i(\ell_i-1)/2$. This is half the $[1,N]$ slack, because only one endpoint moves.

Lemma B of ORBIT_REACH4 (reused, not reproved) needs only that the residue $z$ is off the image, which holds since $x-N\notin I$. It covers the Lemma D site $x^*$ through the $+1$ in $\beta$. Applied to each box $I_i\times J_i^\mp$, it sandwiches the count $C$ in (1):
$$\Big|C-|P_x|\frac{\#D_x}{N^2}\Big|\le|P_x|\frac{\sum_i\ell_i(\ell_i-1)}{2N^2}+K\beta .$$
Now use $\psi_I=C/2$, $\psi^{(N)}=|P_x|/2\le(q-1)/2$, (4′), and $\sum_i\ell_i(\ell_i-1)\le w(\lceil w/K\rceil-1)$:
$$\big|\psi_I-f\psi^{(N)}\big|\le\frac{q-1}{4N^2}\Big(w+w(\lceil w/K\rceil-1)\Big)+\frac{K\beta}2=\frac{(q-1)w\lceil w/K\rceil}{4N^2}+\frac{K\beta}2 .$$
Minimising over $K$ gives $E'(q,w)$. Since $w\le N$, this is at most the $[1,N]$ bracket, so $E'\le E(q)$; the script asserts this too.

**Proof of $(\ast)$.** Take $K=\lceil\varepsilon\sqrt{(q-1)/(2\beta)}\rceil$ and use $\lceil w/K\rceil\le w/K+1$:
$$E'\le\frac{(q-1)\varepsilon^2}{4K}+\frac{(q-1)\varepsilon}{4N}+\frac{K\beta}2\le\varepsilon\sqrt{\tfrac{(q-1)\beta}8}+\tfrac14+\varepsilon\sqrt{\tfrac{(q-1)\beta}8}+\tfrac\beta2 .$$
With $f=\varepsilon^2/2$ and $\psi^{(N)}\ge(q-3)/2$ (Lemma 1, $z$ off the image), this gives $(\ast)$.

**θ form.** $\Lambda_q$ is a quadratic in $\varepsilon$ with positive leading coefficient, increasing for $\varepsilon\ge\varepsilon_0/2$. So $\min_{\varepsilon\in[1-\theta,1]}\Lambda_q(\varepsilon)=\Lambda_q(1-\theta)>0$ when $1-\theta>\varepsilon_0$. The root asymptotics: $a=(q-3)/4$, $b=\sqrt{(q-1)\beta/2}$ and $c=\beta/2+1/4$ give $\varepsilon_0=(b+\sqrt{b^2+4ac})/(2a)\sim(2+\sqrt2)\sqrt{\beta/q}$. The log shows the ratio $3.4142$. $\square$

## 4. Exact computation [exact computation]

From [orbit_reach6.log](orbit_reach6.log), at every site of $(N,2N]$. "dev" is $\max|\psi_I-f\psi^{(N)}|$ over sites off $N+I$. "first 0" is the smallest $x$ off $N+I$ with $\psi_I(x)=0$, which is where the exact positive range ends.

| $q$ | image | $X_{\max}/N$ | dev | dev$/\sqrt q$ | $\max_w E'(q,w)$ | first 0 at $x/N$ ($\varepsilon\sqrt q$) | $\min\psi_I$ on $(N,1.5N]$ vs $\tfrac{q-3}{16}$ |
|---:|---|---:|---:|---:|---:|---|---|
| 101 | identity | 1.9808 | 7.95 | 0.791 | 2,750 | 1.6023 (4.00) | 3 vs 6.1 |
| 101 | $c=1619,v=5606$ | 1.9745 | 7.69 | 0.765 | 2,750 | 1.7026 (2.99) | 4 vs 6.1 |
| 211 | identity | 1.9712 | 11.15 | 0.767 | 4,984 | 1.6633 (4.89) | 6 vs 13.0 |
| 211 | $c=36319,v=3714$ | 1.9827 | 11.96 | 0.823 | 4,984 | 1.5959 (5.87) | 5 vs 13.0 |
| 503 | identity | 1.9872 | 19.19 | 0.856 | 9,793 | 1.8168 (4.11) | 25 vs 31.2 |
| 503 | $c=51631,v=60727$ | 1.9981 | 18.08 | 0.806 | 9,793 | 1.7351 (5.94) | 18 vs 31.2 |
| 1009 | identity | 1.9962 | 27.59 | 0.869 | 16,555 | 1.8377 (5.15) | 49 vs 62.9 |
| 1009 | $c=830549,v=786760$ | 1.9971 | 35.46 | 1.116 | 16,555 | 1.8187 (5.76) | 49 vs 62.9 |
| 2003 | identity | 1.9979 | 35.78 | 0.800 | 27,440 | 1.8455 (6.92) | 98 vs 125.0 |
| 2003 | $c=2647961,v=2814029$ | 1.9994 | 46.43 | 1.037 | 27,440 | 1.8762 (5.54) | 108 vs 125.0 |

At every site the script asserts:
- $\#D_x=w(w+1)/2$ and (4′);
- $\psi_I=0$ and $\psi^{(N)}=q-1$ on $N+I$, and $\psi_I=0$ beyond $X_{\max}$, with $\psi_I(X_{\max})\ge1$;
- $\psi^{(N)}\in\{(q-3)/2,(q-1)/2\}$ off $N+I$, dev $\le E'(q,w)\le E(q)$, and $\psi_I\ge\Lambda_q(\varepsilon)$.

As on $[1,N]$, the proved bound is vacuous at computable $q$; the measured deviation is $O(\sqrt q)$. The log also lists $\min\psi_I$ on $(N,N+\theta N]$ for $\theta=0.25,0.5,0.75,0.9$.

## 5. Status and what stays open

- **[paper proof]** Up to $O(q^{3/4}\log q)$ the load profile on $(N,2N]$ is $\frac{(2-x/N)^2}{2}\psi^{(N)}$, except on $N+I$, where it is $0$. For $q\ge1.2\cdot10^{10}$ the load is positive on $(N,N+\theta N]\setminus(N+I)$ for every $\theta<1-\varepsilon_0(q)$. For a program needing positive loads at all sites up to some $M>N$, the $q$ zeros on $N+I$ (Lemma Z (i)) are unconditional: no error improvement removes them.
- **[open]** Two things stay open:
  - the true error order, $\sqrt q$ by the data, as in ORBIT_REACH4;
  - the exact last positive site. Measured, the first zero off $N+I$ is at $\varepsilon\sqrt q\in[3,7]$; $(\ast)$ only reaches $\varepsilon\gtrsim3.41\sqrt{\beta/q}$.
  - Follow-up: [ORBIT_REACH10](ORBIT_REACH10.md) (P8w) computes the exact first zero for more images and primes, and names the step that blocks a proof.
- Out of scope, as in the task: Singer targets (P8r), general Sidon $I$.

## Reproduce

From this directory:

```sh
python3 -B orbit_reach6.py > /tmp/orbit_reach6.log
cmp /tmp/orbit_reach6.log orbit_reach6.log
```

- Runtime: about 6 min wall time on the shared host (the $q=2003$ load tables dominate). Assertions must be on; the script refuses `-O`.
- It imports `orbit_reach4` (`f`, `beta`, `E`, `random_image`) and `orbit_reach3` (`Target`, `find_red`) unchanged. The randomness is seeded (`random.Random(8536)`).
