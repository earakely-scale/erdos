# The low-stray wheel cap in class $\mathcal L$ is $\Theta(m^{4/5})$, not $\Theta(m^{19/24})$ (Erdős #530, P1j)

This note answers the **[open]** question of [HEAVYDENSE](HEAVYDENSE.md) §3 with **(b)**. There is a layout in class $\mathcal L$ with $t=p(p-1)/6=\Theta(m^{4/5})$ wheels and **no stray four-set at all**: every site has stray load $0<T_5$. So the binding term $0.484\,m^{4/5}$ of the HEAVYDENSE low-stray Theorem is sharp up to the constant. Sharpness of the surviving-wheel Corollary (isolated induced wheels at a stage end) is **not** claimed: the layout supplies six-site blocks with bounded stray load, not a refinement run that forms their wheel edges, and it is left **[open]** (§3, consequence 2). The true cap in $\mathcal L$ is $\Theta(m^{4/5})$, which is $\omega(m^{19/24})$ (exponents $0.8$ vs $0.791\overline6$), and no proof of $t=O(m^{2/3}L)$ (route (a)) can exist. The $o(m)$ conclusion of HEAVYDENSE §3 is untouched. Script: [heavydense3.py](heavydense3.py), log: [heavydense3.log](heavydense3.log).

Notation and class $\mathcal L$ are those of HEAVYDENSE §1: sites $Qu_b+d_i$ ($i\in S_b$, $|S_b|=6$), with (Q) $Q>4\operatorname{span}D'$ and $D'$ Sidon including doubles, (U) distinct bases, and (P) index sets pairwise sharing $\le1$ index; $M$ is the ambient range, $m=\sqrt M$, and $L=\lceil m^{1/8}\rceil$.

## 1. Zero strays is a difference-packing condition [paper proof]

In $\mathcal L$, a stray four-set gives (proof of HEAVYDENSE Lemma 1) four distinct wheels $A,B,C,D$ with $A,C$ sharing a column, $B,D$ sharing a column, and $u_A-u_C=u_B-u_D$. Conversely, any such coincidence with four distinct wheels gives the stray four-set $\{Qu_A+d_i,\,Qu_D+d_j,\,Qu_B+d_j,\,Qu_C+d_i\}$. So a layout has no strays iff every such coincidence repeats a wheel. In particular, there are none when the base differences $u_A-u_C$ over all ordered same-column pairs are pairwise distinct ($E_2=P$), i.e. when the pairs form a *difference packing*. Counting these $P$ nonzero differences inside $[-\Delta,\Delta]$ gives $P\le2\Delta$ (the endpoints $\pm\Delta$ can occur), the only obstruction Lemmas 1–3 use. Lemma 3's hypotheses imply $P\ge12\Delta$ (a consequence its proof derives, not a hypothesis itself), so they fail here.

## 2. Construction [paper proof]

Let $p\equiv1\pmod 6$ be prime, $H\le\mathbb F_p^*$ the subgroup of sixth powers (index 6), $g$ a primitive root and $\beta_j=g^j$ ($j=0,\dots,5$), one representative of each coset of $H$.

- **Wheels:** the points $(x,y)$ with $x\in H$, $y\in\mathbb F_p$. So $t=p(p-1)/6$.
- **Columns:** the pairs $(s,j)\in\mathbb F_p\times\{0,\dots,5\}$, so $n=6p$. Wheel $(x,y)$ lies in column $(s,j)$ iff $y=sx+\beta_j$, i.e. on the affine line $\ell_{s,j}$. For each $j$ exactly one $s=(y-\beta_j)/x$ works, so every wheel has exactly 6 columns. Each column holds the $|H|=(p-1)/6$ wheels of $\ell_{s,j}$ with $x\in H$.
- **(P):** two wheels sharing two columns would put two distinct points on two distinct lines.
- **Bases:** fix $\mathbb F_{p^3}=\mathbb F_p[\theta]$ ($\theta$ a root of an irreducible cubic) and a generator $\gamma$ of $\mathbb F_{p^3}^*$. Then $u(x,y)=\log_\gamma(x+y\theta)\in[0,p^3-2]$. This is (U), since $x+y\theta$ determines $(x,y)$, and $\Delta<p^3$.
- **Offsets:** any Sidon-including-doubles $D'$ of size $n$ and $Q>4\operatorname{span}D'$. The script uses the CHAIN2/BOUND ruler, $Q=4\operatorname{span}+3$ and sites $Qu+d_i+1$.

**Theorem.** This layout lies in $\mathcal L$ and has no stray four-set. Hence every site has stray load $0<T_5$, and at step 1 no wheel site is rule-5 eligible through four-sets inside $X$.

*Proof.* By §1, suppose $u_A-u_C=u_B-u_D$ with $A,C\in\ell_{s,j}$ and $B,D\in\ell_{s',k}$ (wheels, $A\ne C$, $B\ne D$). The integers agree, so they agree mod $p^3-1$: $z_Az_D=z_Bz_C$ in $\mathbb F_{p^3}$, with $z=x+y\theta$. Both sides are products of two polynomials of degree $\le1$ in $\theta$, so they have degree $\le2<3$ and are equal in $\mathbb F_p[T]$. Write $z=x(1+aT)$ with $a=y/x$ (all $x\ne0$). Comparing constant terms gives $x_Ax_D=x_Bx_C$. Then $(1+a_AT)(1+a_DT)=(1+a_BT)(1+a_CT)$, so $\{a_A,a_D\}=\{a_B,a_C\}$.

- If $a_C=a_A$, then $C=\mu A$ with $\mu=x_C/x_A$, so $A,C$ lie on a line through $0$. But $\ell_{s,j}$ misses $0$ ($\beta_j\ne0$) and meets that line at most once, so $C=A$, a contradiction.
- Otherwise $a_B=a_A$ and $a_D=a_C$. With $\lambda=x_B/x_A\in H$ (both in $H$), this gives $B=\lambda A$ and $D=\lambda C$. The distinct points $\lambda A,\lambda C$ lie on $\lambda\ell_{s,j}=\{y=sx+\lambda\beta_j\}$, so $\ell_{s',k}=\lambda\ell_{s,j}$, i.e. $s'=s$ and $\beta_k=\lambda\beta_j$. Since $\lambda\in H$, $\beta_k$ and $\beta_j$ lie in the same coset of $H$, so $k=j$ and $\lambda=1$. Then $B=A$ and $D=C$: the same ordered pair, not a coincidence of two pairs.

So all same-column differences are distinct, and by §1 there is no stray. ∎

## 3. Scaling [paper proof]

For the ruler $d_i=(20q+1)i+10(i^2\bmod q)$, with $q$ the least prime $\ge n$ and $q<2n$ (Bertrand), we have $\operatorname{span}D'\le(20q+1)(n-1)+10(q-1)\le41n^2$. Then $Q\le164n^2+3$ and
$$M\le Q(p^3-2)+\operatorname{span}+1\le168\,n^2p^3=6048\,p^5 .$$
So $m^{4/5}\le6048^{2/5}p^2<32.6\,p^2$, and
$$t=\frac{p(p-1)}6\ \ge\ \Bigl(1-\frac1p\Bigr)\frac{m^{4/5}}{6\cdot6048^{2/5}}\ >\ \Bigl(1-\frac1p\Bigr)\frac{m^{4/5}}{196}.$$
Hence $t=\Theta(m^{4/5})$ and $t/m^{19/24}\ge c\,m^{1/120}\to\infty$. A Sidon $D'$ with $\operatorname{span}\approx n^2$ (Singer) improves the constant but not the exponent.

For a general $M$, take the largest admissible prime $p\equiv1\pmod6$ with $6048p^5\le M$. Primes in that progression have ratio $\to1$, so $t\ge(1-o(1))\,m^{4/5}/196$ for all large $M$.

**Consequences.**
1. The HEAVYDENSE low-stray Theorem is sharp in order: $0.484\,m^{4/5}$ cannot be replaced by $o(m^{4/5})$, in particular not by $O(m^{2/3}L)$. Of the three routes, (a) is impossible for that Theorem. The constant gap is at most a factor $0.484\cdot196\approx95$.
2. Sharpness of the surviving-wheel Corollary is **[open]**. The Corollary counts isolated *induced* $W_5$s at a stage end, and this note only supplies six-site blocks with stray load $0$; it supplies no refinement run that forms their wheel edges. Indeed, at $p=13$ with $C=X$, $I=\emptyset$, $L=4$, replaying both accepted refinement tables leaves all 156 sites live with zero edges, hence zero induced wheels among the 26 blocks (reviewer replay, north-wren 65734). So the layout bounds the low-stray Theorem only; whether some stage output (with CHAIN2's helper/booster sites forming the wheels) attains $\Theta(m^{4/5})$ surviving wheels is a full-chain question outside this core-only class, and belongs with P1i (HEAVYDENSE §4). *Answered for one stage in [HEAVYDENSE4](HEAVYDENSE4.md) (P1l): with five partial helper translates and no boosters, $(1-o(1))t$ of these blocks end one refiner stage as isolated induced $W_5$s, range $O(M)$.*
3. $o(m)$ still holds in $\mathcal L$ ($4/5<1$), so the HEAVYDENSE §3 conclusion that $\Theta(m)$ isolated wheels cannot survive in $\mathcal L$ is unchanged.

## 4. Exact computation [exact computation]

`python3 -IB heavydense3.py 7 13 19 31 37 43 > heavydense3.log` (≈25 s; stdout deterministic, timings to stderr). For each $p$ the script does the following:

- It builds the layout above and asserts class $\mathcal L$: Sidon $D'$, $Q>4\operatorname{span}$, distinct bases, 6 distinct columns per wheel, $|H|$ wheels per column, and no column pair occurring twice, which is (P).
- It asserts $t=p(p-1)/6$, $\operatorname{span}\le41n^2$, $M\le6048p^5$ and $t\ge(1-1/p)\,m^{4/5}/(6\cdot6048^{2/5})$.
- It enumerates every additive four-set of $X$ exactly and asserts **zero strays** and $E_2=P$ for the construction (`u=log`).
- For comparison it reruns the same packing with three other base choices: arithmetic $u=0..t-1$, random distinct in $[0,\Delta_{\log}]$ (seeded), and greedy Sidon (Mian–Chowla). It asserts HEAVYDENSE Lemmas 1–2 on all 24 rows.

| p | t | n | u | Δ | P | E₂ | strays | max stray load | t/m^{4/5} |
|---|---|---|---|---|---|---|---|---|---|
| 31 | 155 | 186 | log | 29524 | 3720 | 3720 | 0 | 0 | 0.00663 |
| 31 | 155 | 186 | arith | 154 | 3720 | 62248 | 14501 | 95 | 0.05425 |
| 31 | 155 | 186 | rand | 28870 | 3720 | 3996 | 68 | 3 | 0.00665 |
| 37 | 222 | 222 | log | 50626 | 6660 | 6660 | 0 | 0 | 0.00670 |
| 37 | 222 | 222 | rand | 49787 | 6660 | 7264 | 149 | 4 | 0.00671 |
| 43 | 301 | 258 | log | 78918 | 10836 | 10836 | 0 | 0 | 0.00671 |
| 43 | 301 | 258 | sidon | 524306 | 10836 | 10836 | 0 | 0 | 0.00314 |

The construction keeps $t/m^{4/5}$ flat at about $0.0066$, while the greedy Sidon bases need $\Delta\approx t^{2.3}$ and their ratio falls. The random bases in the same range have a few strays whose number grows with $p$. The flat ratio is the predicted $\Theta(m^{4/5})$: the zero-stray property is algebraic, not an accident of small $p$.

Claim labels: §§1–3 [paper proof]; §4 and the table [exact computation]; consequence 2 (Corollary sharpness for actual stage outputs) [open]; the $p=13$ zero-edge replay in consequence 2 is the reviewer's run, not part of heavydense3.py.
