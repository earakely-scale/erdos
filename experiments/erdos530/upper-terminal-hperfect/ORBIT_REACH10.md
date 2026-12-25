# Where exact positivity ends on $(M,2M]$ for Bose–Chowla and Ruzsa images (Erdős #530, P8w)

This follows up [ORBIT_REACH6](ORBIT_REACH6.md) §5 (Bose, $M=N=q^2-1$) and [ORBIT_REACH9](ORBIT_REACH9.md) §5 (Ruzsa, $M=n=p(p-1)$), second [open] item: the exact last positive site.

**Outcome: (b) exact computation, plus (c) a reduction naming the blocking step.** No (a) is claimed.

- **What "last positive site" means.** By Lemma Z (ii)/(iii) and Lemma Z$_R$ (ii)/(iii) [paper proof, ORBIT_REACH6/9], the literal last positive site is always $X_{\max}=b_{(\mathrm{top})}+b_{(\mathrm{top}-1)}-b_{(1)}$, and $X_{\max}\le2M-3$. So zeros at $\varepsilon\sqrt q\le 3/q^{3/2}$ always exist, and the second branch of (a) holds trivially in that literal sense. The useful quantity is the **first zero** $x_0$ off $M+I$. On $(M,x_0)$, $\psi_I>0$ off $M+I$. Write $\varepsilon_0=(2M-x_0)/M$. The tables report $\varepsilon_0\sqrt q$ (or $\varepsilon_0\sqrt p$), plus $X_{\max}$ and the number of zeros off $M+I$ in $[x_0,X_{\max}]$.
- **[exact computation]** I computed $x_0$ exactly for 284 Bose images and 49,534 Ruzsa images (table below). Every first zero from orbit_reach6.log (10 images) and orbit_reach9.log (8 images) is reproduced; the script parses those images and values from the logs and asserts agreement.
  - Bose, $q=101,\dots,4001$: $\varepsilon_0\sqrt q\in[2.850,\,7.037]$ over all 284 images.
  - Ruzsa, $p\ge101$: $\varepsilon_0\sqrt p\in[2.677,\,6.967]$ over all 278 images.
  - Ruzsa, $5\le p\le47$: $\varepsilon_0\sqrt p\in[1.678,\,4.760]$, with every affine image at $p\le13$.
- **[exact computation] The scaled first zero grows with $q$.** The median of $\varepsilon_0\sqrt q$ rises steadily:
  - Bose: $3.92, 4.37, 5.02, 5.63, 6.30, 6.44$ at $q=101,211,503,1009,2003,4001$;
  - Ruzsa: $2.07$ at $p=5$, $3.52$ at $47$, then $4.02, 4.75, 5.37, 5.85, 6.07$ at $p=101,\dots,2003$.

  The minima rise too: Bose $2.85\to5.94$, Ruzsa $2.68\to5.25$ for $p\ge101$. So the $[3,7]$ window quoted in ORBIT_REACH6/9 is a feature of the measured range, not a constant.
- **[heuristic, not proved]** Model $\psi_I(x)$ near $2M$ as Poisson with mean $\lambda=\varepsilon^2q/4$. About $\varepsilon M$ sites lie at scale $\varepsilon$. The first zero then sits where $\varepsilon M e^{-\varepsilon^2q/4}\approx1$, which gives $\varepsilon_0\sqrt q\approx2\sqrt{\ln(\varepsilon_0M)}\approx\sqrt{6\ln q}$. The model predicts growth at rate $\sqrt{\ln q}$, and the data grow. Its constant is too high: it gives $5.3$ at $q=101$ and $6.8$ at $q=2003$, while the medians are $3.9$ and $6.3$.
- **[open]** Whether $\varepsilon_0\sqrt q\to\infty$. Neither branch of (a) with constants is proved. The data suggest that a constant lower bound $c_1$ is true and that no constant upper bound $c_2$ (for the first zero) exists.

[Script](orbit_reach10.py) · [Log](orbit_reach10.log)

## 1. Method [exact computation]

Here $\psi_I(x)=\#\{a\in I,\ b<b'\in I:\ b+b'-a=x\}$ at $x\in(M,2M]$. Fix one image.

1. **Subset lower bound.** Count only the triples whose $a$ is one of the $48$ smallest points of $I$; call this $\psi_{\rm sub}\le\psi_I$. Where $\psi_{\rm sub}>0$, $\psi_I>0$. Let $lo$ be the first site off $M+I$ with $\psi_{\rm sub}=0$.
2. **Exact window.** For $x\ge lo$, only $b,b'>lo-M$ (since $b+b'=x+a>x$) and $a\le2M-lo$ (since $a=b+b'-x\le2M-x$) can occur. A bincount over those two windows gives $\psi_I$ exactly on $[lo,2M]$, and $x_0$ is its first zero off $M+I$. The script asserts $\psi_I=0$ beyond $X_{\max}$ and $\psi_I(X_{\max})\ge1$ whenever $X_{\max}\ge lo$.
3. **Cross-checks.** For every image at $q,p\le211$ except the exhaustive $p=11,13$ pass (that is, all of Bose $q\le211$, Ruzsa $p=5,7$, $17\le p\le47$ and $p=101,211$), the script recomputes the full profile with all triples, as `orbit_reach6.beyond` does. It asserts the same $x_0$, the same window profile and the same zero count.

Ranges, all asserted:
- **Bose.** $q=101,211,503,1009,2003,4001$. At $q\le2003$: the ORBIT_REACH6 images, then $100,100,40,20,10$ seeded random images. At $q=4001$: 4 random images.
- **Ruzsa.**
  - Every $(g,u,v)$ at $p=5,7,11,13$.
  - Every primitive root plus 30 random images at each prime $17\le p\le47$.
  - At $p=101,211,503,1009$: the ORBIT_REACH9 images, then $100,100,40,20$ random images.
  - At $p=2003$: 10 random images.

## 2. Data [exact computation]

From [orbit_reach10.log](orbit_reach10.log); $\varepsilon_0\sqrt{\cdot}$ as min / median / max over the images.

| family | prime | images | min | median | max |
|---|---:|---:|---:|---:|---:|
| Bose | 101 | 102 | 2.850 | 3.915 | 5.195 |
| Bose | 211 | 102 | 3.127 | 4.366 | 6.233 |
| Bose | 503 | 42 | 4.108 | 5.021 | 6.995 |
| Bose | 1009 | 22 | 4.611 | 5.628 | 6.343 |
| Bose | 2003 | 12 | 5.543 | 6.298 | 7.025 |
| Bose | 4001 | 4 | 5.936 | 6.438 | 7.037 |
| Ruzsa | 5–13 (all images) | 48,880 | 1.719 | 2.07–2.97 | 3.582 |
| Ruzsa | 17–47 | 376 | 1.678 | 2.80–3.52 | 4.760 |
| Ruzsa | 101 | 102 | 2.677 | 4.024 | 5.258 |
| Ruzsa | 211 | 102 | 3.178 | 4.746 | 6.058 |
| Ruzsa | 503 | 42 | 4.107 | 5.370 | 6.840 |
| Ruzsa | 1009 | 22 | 4.802 | 5.851 | 6.617 |
| Ruzsa | 2003 | 10 | 5.254 | 6.070 | 6.967 |

The log gives the per-prime rows for each $p\le47$. Past $x_0$ the profile is mostly positive but has many zeros. For example, Bose $q=2003$ (identity) has $182{,}399$ zeros off $N+I$ in $[x_0,X_{\max}]$, which is $30\%$ of that range.

## 3. The blocking step for (a) [paper proof of the reduction; the needed estimate is open]

Take Bose; Ruzsa is the same with $E'_R$. At $\varepsilon=c/\sqrt q$ the main term is $f\psi^{(N)}\approx\varepsilon^2(q-1)/4\approx c^2/4$, a **constant**. So the first branch of (a) with constant $c_1$ needs, for all $\varepsilon\ge c_1/\sqrt q$ and all $x$ off $N+I$,
$$\big|\psi_I(x)-f(x/N)\psi^{(N)}(x)\big|\ <\ \tfrac{\varepsilon^2(q-3)}{4},$$
that is, an absolute error $O(1)$ at $\varepsilon\asymp q^{-1/2}$. In Theorem A′ (ORBIT_REACH6 §3) every box costs $\beta(q)/2$ through Lemma B of ORBIT_REACH4. Even one box ($K=1$) costs $\beta/2\asymp\sqrt q\log^2q$. This Weil-type box discrepancy is the step that blocks (a).

What is needed is a count of triples in the corner box $(x-N,N]^2\times[1,w]$ with $w=\varepsilon N\asymp q^{3/2}$, with error $o\big((\varepsilon\sqrt q)^2\big)$ uniformly in $x$. The box holds only about $\varepsilon q$ points of $I$ on each side, so an $O(1)$ error for this count is a pointwise statement. Complete character sums cannot give it. The Poisson heuristic also suggests it is false for every fixed $c_1$ smaller than $\varepsilon_0\sqrt q$, since that quantity grows. A proof of $\varepsilon_0\sqrt q\ge c_1$ would need an equidistribution input for short intervals of discrete logarithms, with $O(1)$ error at length $q^{3/2}$ in a group of order $q^2$. I know of no such input. Ruzsa ($\Lambda\asymp\log^2p$ per box, ORBIT_REACH9) is blocked at the same place.

## Reproduce

From this directory:

```sh
python3 -IB orbit_reach10.py > /tmp/orbit_reach10.log
cmp /tmp/orbit_reach10.log orbit_reach10.log
```

- Runtime: about 7.5 min on the shared host. The exhaustive $p=13$ pass and the brute-force cross-checks dominate. Timing goes to stderr only. Assertions must be on; the script refuses `-O`.
- It imports, unchanged:
  - `orbit_reach3`: `Target`, `find_red`;
  - `orbit_reach4`: `random_image`;
  - `orbit_reach8`: `Ruzsa`, `prim_roots`, `lift`, `random_image`.

  It also reads orbit_reach6.log and orbit_reach9.log. Seeds: `random.Random(85360)` (Bose), `random.Random(85370)` (Ruzsa).
