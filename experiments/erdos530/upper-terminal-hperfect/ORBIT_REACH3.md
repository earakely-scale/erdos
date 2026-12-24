# Question (Q) of ORBIT_REACH2 against Bose–Chowla and Singer targets (Erdős #530, P8o)

This follows up [ORBIT_REACH2](ORBIT_REACH2.md) §2. Question (Q) there asks for a Sidon target $I\subseteq[1,M]$ with $|I|\ge cm$ and $\Theta(m)$ disjoint unit pairs in a window of width $o(M)$, each pair with a site $x\notin I$ of $I$-quad load
$$\psi_I(x)=\#\{a\in I:\ x+a=b+c\ \text{for some } b\ne c\in I\}\ \le\ \ell^3+1080m^{7/8}+3\ell .$$
So far loads had been measured only against the Erdős–Turán set $I_{ET}$. This note measures them against the two dense algebraic families named in ORBIT_REACH2 §2.

**Outcome.** Answer (b) for (Q) is **not** proved in general. What is shown:

- **[exact computation]** At ORBIT_WINDOW's row $L=6$, every one of the 332 middle sites, at every tested translate, has $\psi_I(x)\ge$ 576,610 ($=$ 0.3433$\,m$) against a Bose–Chowla target ($q=1{,}679{,}609$, $|I|/m=0.999996$) and a Singer target ($q=1{,}679{,}479$, $|I|/m=0.99992$). Both the identity image and one random affine image $c\cdot S+v \bmod N$ of each were tested. Every load exceeds both the ordinary $T_5=46{,}656$ and the final $T_5=221{,}184$ (§2).
- **[paper proof]** Lemma 1: for the Bose–Chowla family, the load **mod $N$** is exactly $(q-3)/2$, $(q-1)/2$ or $q-1$ at every residue. The proof is a quadratic-character-sum count. Lemma 2: the loads of the at most three integer copies $x+kN$ of a residue sum to it, $\sum_k\psi_I(x+kN)=\psi^{(N)}(x)$.
- **[sampled computation, heuristic]** The integer load follows $\psi_I(x)\approx\psi^{(N)}(x)\,f(x/N)$ to within about $0.002$ at every tested site, where $f$ is the density of $U_1+U_2-U_3$ for independent uniform $U_i$ (§3).
- **[open]** Two things are open: an unconditional pointwise $\psi_I(x)=\Omega(m)$ for the lifted Bose or Singer sets, which needs equidistribution of the three discrete logs along the curve of Lemma 1 (§3), and any bound for a *general* Sidon $I$ of density $\ge c$. So (Q) stays open. These two families, which are the natural candidates, give no positive instance.

[Script](orbit_reach3.py) · [Log](orbit_reach3.log)

## 1. Construction [exact computation]

Both targets are built by [orbit_reach3.py](orbit_reach3.py).

- **Bose–Chowla.** $q$ is prime and $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-At-B)$, with $t$ primitive. The residue set is $\mathcal B=\{\log_t(t+\gamma):\gamma\in\mathbb F_q\}\subseteq\mathbb Z_N$, $N=q^2-1$, which has $q$ elements and is Sidon mod $N$.
- **Singer.** $\mathbb F_{q^3}=\mathbb F_q[t]/(t^3-r_1t-r_0)$, where $t$ generates $\mathbb F_{q^3}^*/\mathbb F_q^*$. The residue set is $\mathcal S=\{\log(t+\gamma)\}\cup\{\log 1\}\subseteq\mathbb Z_N$, $N=q^2+q+1$. Logs are projective, taken mod $N$. It has $q+1$ elements.
- **Image and lift.** The image is $\{c s+v \bmod N\}$ with $\gcd(c,N)=1$. It is lifted to $[1,N]$ by $r\mapsto r$ if $r\ne0$, else $N$, exactly as in `reachdense3.part_a`, so the lift is Sidon in $\mathbb Z$.
- **Discrete logs.** All $q$ discrete logs come from a vectorised Pohlig–Hellman. The primes $q$ were chosen so that every prime-power factor of $N$ is small:
  - Bose: $N=2^4\cdot3\cdot5\cdot7\cdot89\cdot337\cdot55987$.
  - Singer: $N=3\cdot7\cdot13\cdot337\cdot2281\cdot13441$.
- **Admissibility.** $q\ge\lceil4m/5\rceil=1{,}343{,}693$ and $N\le M$. So these are admissible dense targets at this row in the sense of REACHDENSE3, with $|I|\ge cm$, $c=4/5$.

**Load routine.** ORBIT_REACH2's $\psi$ routine, `reachdense.ErdosTuran.psi`, is specific to $I_{ET}$ because it solves $i+j$, $i^2+j^2 \bmod p$. So a routine for the new families is needed. It is tied to the old one through a shared brute force, as described at the end of this paragraph. For $x\notin I$, put $z=c^{-1}(x-v)\bmod N$. Then $x+a\equiv b+b'\pmod N$ with $a,b,b'$ in the image is equivalent to
$$t^z\,(t+\gamma_a)=(t+\gamma_b)(t+\gamma_{b'})$$
in $\mathbb F_{q^2}$. For Singer it is the same up to an $\mathbb F_q^*$ factor, with the point $1$ allowed as a factor. Given $\gamma_a$, the right side is a monic quadratic, so $\{\gamma_b,\gamma_{b'}\}$ are its roots. They exist and are distinct exactly when its discriminant is a nonzero square. The integer condition $x+a=b+b'$ is then checked on the lifts. The script asserts this routine against brute force at every $x\in[1,3N+2]$ off $I$, for Bose $q=5,7,11$ and Singer $q=5,7$, each with the identity image and three random images. It also asserts that the residue sets equal those of the unchanged `reachdense3.primitive_field`, and that the brute force agrees with the unchanged `reachdense.ErdosTuran.psi` at $p=7$.

## 2. Loads at the $L=6$ row [exact computation]

The row is the one in ORBIT_REACH2 §3: $m=6^8=1{,}679{,}616$, $M=m^2$, $\ell=36$, $P=166$, 332 middle sites. The middle band is $[705{,}277{,}476{,}864,\ 721{,}802{,}064{,}928]$, with width $0.00586M$. The translates are the five of ORBIT_REACH2 ($t=0$ and $t=k(M-\max H)/4$). Random images were tested at the first two translates only.

| target | image | $t$ | in $I$ | $\min\psi$ | $\max\psi$ | mean $\psi$ | $\min\psi/m$ | above final $T_5$ | $\psi^{(N)}$ range |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Bose | identity | 0 | 0 | 576,893 | 580,134 | 578,601.6 | 0.3435 | 332/332 | 839,803–839,804 |
| Bose | identity | 176,315,206,660 | 0 | 599,414 | 602,724 | 601,152.5 | 0.3569 | 332/332 | 839,803–839,804 |
| Bose | identity | 352,630,413,320 | 0 | 616,116 | 618,273 | 617,187.4 | 0.3668 | 332/332 | 839,803–839,804 |
| Bose | identity | 528,945,619,980 | 0 | 625,614 | 627,554 | 626,644.1 | 0.3725 | 332/332 | 839,803–839,804 |
| Bose | identity | 705,260,826,640 | 0 | 628,512 | 630,651 | 629,599.3 | 0.3742 | 332/332 | 839,803–839,804 |
| Bose | $c=1446882981431$, $v=2451610226899$ | 0 | 0 | 576,864 | 579,992 | 578,437.4 | 0.3434 | 332/332 | 839,803–839,804 |
| Bose | $c=1446882981431$, $v=2451610226899$ | 176,315,206,660 | 0 | 599,322 | 602,223 | 600,992.5 | 0.3568 | 332/332 | 839,803–839,804 |
| Singer | identity | 0 | 0 | 576,610 | 579,882 | 578,319.2 | 0.3433 | 332/332 | 839,739–839,740 |
| Singer | identity | 176,315,206,660 | 0 | 599,572 | 602,381 | 600,885.1 | 0.3570 | 332/332 | 839,739–839,740 |
| Singer | identity | 352,630,413,320 | 0 | 615,860 | 618,583 | 616,939.7 | 0.3667 | 332/332 | 839,739–839,740 |
| Singer | identity | 528,945,619,980 | 0 | 625,179 | 627,640 | 626,464.6 | 0.3722 | 332/332 | 839,739–839,740 |
| Singer | identity | 705,260,826,640 | 0 | 628,280 | 630,411 | 629,395.6 | 0.3741 | 332/332 | 839,739–839,740 |
| Singer | $c=987131849842$, $v=2670573416778$ | 0 | 0 | 576,681 | 579,654 | 578,196.3 | 0.3433 | 332/332 | 839,739–839,740 |
| Singer | $c=987131849842$, $v=2670573416778$ | 176,315,206,660 | 0 | 599,422 | 602,288 | 600,921.5 | 0.3569 | 332/332 | 839,739–839,740 |

"In $I$" counts middle sites of the translate that lie in $I$. Assertions in the script:

- at most one middle unit pair lies inside $I$ (Sidon);
- every Bose mod-$N$ load lies in $\{(q-3)/2,(q-1)/2,q-1\}$ (Lemma 1).

**What the table shows.** No site comes near the allowance (1) of ORBIT_REACH2. Every load is above the *final* $T_5=1024L^3=221{,}184$, unlike for $I_{ET}$, where many loads were below it. So against these targets, survival of a middle site at *either* stage needs recorded $I$-partners by REACHDENSE (L). At the ordinary stage that means at least $\lceil(\min\psi-46{,}656-104)/15\rceil=$ 35,324 records per site.

**Runtime.** 11:59.92 wall time and 440 MB peak RSS (GNU time, which reports the largest process; four worker processes ran at once), on a shared 4-core host at load about 10.

## 3. Why the loads are $\Theta(q)$

**Lemma 1 [paper proof].** For the Bose–Chowla set and any $z\in\mathbb Z_N$, the number $\psi^{(N)}(z)$ of $\gamma\in\mathbb F_q$ such that $t^z(t+\gamma)=(t+g)(t+h)$ with $g\ne h\in\mathbb F_q$ lies in $\{(q-3)/2,(q-1)/2,q-1\}$.

*Proof.* Write $t^z=z_0+z_1t$. Then
$$t^z(t+\gamma)=\big(z_0\gamma+z_1B\big)+\big(z_0+z_1\gamma+z_1A\big)t,$$
and $(t+g)(t+h)=(gh+B)+(g+h+A)t$. So $g+h=S(\gamma):=z_0+(z_1-1)A+z_1\gamma$ and $gh=P(\gamma):=z_0\gamma+(z_1-1)B$. Distinct roots $g,h\in\mathbb F_q$ exist iff $\Delta(\gamma)=S^2-4P$ is a nonzero square.

- If $z_1=0$, then $z_0\ne0$ and $\Delta$ is linear and nonconstant in $\gamma$. It takes every value once, so the count is $(q-1)/2$.
- If $z_1\ne0$, $\Delta$ is quadratic with square leading coefficient $z_1^2$. Let $n_0\in\{0,1,2\}$ be its number of roots and $\chi$ the quadratic character. The count is $(q-n_0+\sum_\gamma\chi(\Delta(\gamma)))/2$.
  - If $\operatorname{disc}\Delta\ne0$, the classical evaluation $\sum_\gamma\chi(a\gamma^2+b\gamma+c)=-\chi(a)$ gives $-1$, and $n_0\in\{0,2\}$. The count is $(q-1)/2$ or $(q-3)/2$.
  - If $\operatorname{disc}\Delta=0$, then $\Delta=z_1^2(\gamma-r)^2$. The sum is $q-1$ and $n_0=1$, so the count is $q-1$. $\square$

Each such $\gamma$ is one $a\in I$ with $x+a\equiv b+b'\pmod N$, $b\ne b'$. Sidon mod $N$ makes the pair unique.

**Lemma 2 [paper proof].** With the lift to $[1,N]$, for every integer $x$, $\sum_{k\in\mathbb Z}\psi^{\mathbb Z}(x+kN)=\psi^{(N)}(x)$. Here $\psi^{\mathbb Z}(y)$ counts $a$ with $y+a=b+b'$ in $\mathbb Z$. Only $k$ with $x+kN\in[2-N,2N-1]$ contribute, so at most three terms.

*Proof.* Each mod-$N$ solution $(a,\{b,b'\})$ has a unique integer $y=b+b'-a\equiv x$. $\square$

So among the three copies $x-N,x,x+N$, one carries load $\ge(q-3)/6$. This bound is not pointwise, which is why it does not settle (Q) by itself.

**Lifted loads [sampled computation, heuristic].** If the three logs $(b,b',a)$ of a mod-$N$ solution behaved like independent uniform points of $[0,N]$, the fraction kept at copy $x$ would be the density $f(u)$ of $U_1+U_2-U_3$ at $u=x/N$. That density is $f(u)=(1+2u-2u^2)/2$ on $[0,1]$ and $(2-u)^2/2$ on $[1,2]$; the three copies sum to 1. The log gives the measured range of $\psi^{\mathbb Z}/\psi^{(N)}$ at each translate (identity images). Next to it is $f(x/N)$ at the two ends of the translated band, computed here from the log's band and $N$:

| target | $t$ | measured $\psi^{\mathbb Z}/\psi^{(N)}$ | $f(x/N)$ over the band |
|---|---:|---:|---:|
| Bose | 0 | 0.6869–0.6908 | 0.6875–0.6904 |
| Bose | 176,315,206,660 | 0.7138–0.7177 | 0.7148–0.7170 |
| Bose | 352,630,413,320 | 0.7336–0.7362 | 0.7344–0.7358 |
| Bose | 528,945,619,980 | 0.7450–0.7473 | 0.7461–0.7468 |
| Bose | 705,260,826,640 | 0.7484–0.7510 | 0.7500–0.7500 |
| Singer | 0 | 0.6867–0.6906 | 0.6875–0.6904 |
| Singer | 176,315,206,660 | 0.7140–0.7173 | 0.7149–0.7170 |
| Singer | 352,630,413,320 | 0.7334–0.7366 | 0.7344–0.7358 |
| Singer | 528,945,619,980 | 0.7445–0.7474 | 0.7461–0.7468 |
| Singer | 705,260,826,640 | 0.7482–0.7507 | 0.7500–0.7500 |

**Where a proof of $\psi_I(x)=\Omega(m)$ breaks [open].** The ratio above is the joint distribution of $(\log(t+\gamma),\log(t+g),\log(t+h))/N$ along the curve $\{(\gamma,g,h):(t+g)(t+h)=t^z(t+\gamma)\}$. Proving it would make $\psi^{\mathbb Z}(x)\ge\psi^{(N)}(x)\min f-o(q)\ge q/4-o(q)$ for every $x\in[1,N]$, since $f\ge1/2$ on $[0,1]$. A natural route is Erdős–Turán–Koksma with multiplicative characters of $\mathbb F_{q^2}^*$ and Weil bounds on that curve, but nondegeneracy of the character products on the curve has not been checked, so this step is **[open]**. Sites with $x>N$ are covered by the same formula with $f$ on $[1,2]$, which tends to 0 only as $x\to2N$. That is far outside the host band, since $x\le M\approx N$.

**Update (P8q).** [ORBIT_REACH4](ORBIT_REACH4.md) closes this step for the Bose–Chowla family, every affine image included: $|\psi_I(x)-f(x/N)\psi^{(N)}(x)|=O(q^{3/4}\log q)$ at every $x\in[1,N]\setminus I$ [paper proof].

For a **general** Sidon $I$ with $|I|\ge cm$, no pointwise lower bound is known here. The mean-load identity of ORBIT_REACH2 §1 cannot exclude $\Theta(m)$ low-load sites. So (Q), and with it answer (b) for ORBIT_WINDOW's host, stays **[open]**. The Ruzsa images of REACHDENSE2 were not measured.

## Reproduce

From this directory:

```sh
python3 -B orbit_reach3.py > /tmp/orbit_reach3.log
cmp /tmp/orbit_reach3.log orbit_reach3.log
```

Assertions must be enabled (the script refuses `-O`). It imports `orbit_reach`, `reachdense`, `reachdense3` and `reach_fastrefine` unchanged, and uses four worker processes.
