# REACHIND5: REACHIND3's criterion (2) on every $F(a,b)$ final-table host with $L(a,b)\le10$ (Erdős #530, BOUND P5i, t-b195715473)

This closes the sweep that [REACHIND3.md §4](REACHIND3.md) leaves **[open]**. That item covers the $F(a,b)$ final-table hosts of [INDUCED_TERM2.md](INDUCED_TERM2.md) at levels $L(a,b)\le10$, where REACHIND3's paper bound does not apply. It does not use the refiner: criterion (2) needs only $n$, $R$ and $\Delta$. [Script](reachind5.py) · [Log](reachind5.log)

(Named REACHIND5 because P5h's [REACHIND4.md](REACHIND4.md) took the previous name; the two notes are unrelated.)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer.**
- **The set is finite and listed [paper proof + exact computation].** It contains every odd $5\le a\le b$ for INDUCED_B, and every one with $b\ge7$ for INDUCED5, whose final-table level $L(a,b)$ is at most 10. There are 1,458 INDUCED_B pairs (levels 7–10) and 85,384 INDUCED5 pairs (levels 6–10). Completeness rests on §2's necessary conditions, which are proved on paper, followed by an exhaustive scan of the finite range they leave.
- **Criterion (2) holds at $L(a,b)$ on 85,921 of the 86,842 hosts [exact computation].** On these hosts REACHIND3 §2's theorem applies unchanged. The ordinary stage at $\ell=L^2$ is idle, and INDUCED_TERM2's final-stage input is passed on as it is. This holds at every level $L(a,b)\le L\le10$ too.
- **921 INDUCED5 hosts at $L(a,b)=8$ fail (2), all in clause 2 only, by between 43 and 74,343 against $3L^6=786{,}432$ [sharp open].** Their $Q$ is empty ($D_c=1024<L^4=4096$), so (G0) is vacuous; the failure is not a $Q\ne\varnothing$ issue. What fails is the coarse vertex bound $(n-1)(R-2)$. For each of these pairs, (2) holds at $L=9$ and $L=10$, and the host at those levels is also an INDUCED_TERM2 final-table host, since (1) holds at every $L\ge L(a,b)$. So every pair has *some* final-table host whose ordinary stage is idle. Whether the stage is idle on the level-8 host itself stays **[open]** here. **Update (P5k):** [REACHIND7.md](REACHIND7.md) proves it is idle on all 921, via an exact (N3) vertex count in place of $(n-1)(R-2)/3$ ($V^{*\prime}\le110{,}720<L^6$). The log lists each such pair with the failing clause and its value.
- No pair has $L(a,b)\le5$. REACHIND3's worry about $D_c\ge L^4$, and hence $Q\ne\varnothing$, at $L\le5$ therefore does not arise. Every pair at $L(a,b)=6,7$ passes.

## 1. What is checked

INDUCED_TERM2 §1's final-table host for a placement at level $L$ satisfies condition (1):
$$\Delta<L,\qquad R<16L^2,\qquad (n-1)R<3072L^3,\qquad 4(H+\Lambda)<A=\lfloor L^{16}/(4\cdot5^{K-1})\rfloor .$$
$L(a,b)$ is the least $L\ge4$ at which (1) holds, and (1) then holds at every larger $L$ (INDUCED_TERM2 §4). REACHIND3's criterion (2) is
$$R+32L^2<L^4\quad\text{and}\quad (n-1)(R-2)+6\Delta(16L^2+1)<3L^6 .$$
Here $n=a+b+2$, $R=r_s+r_d$ for the placement's sites, and $\Delta=3$.

## 2. Completeness [paper proof]

**Lemma.** If (1) holds at level $L$ for a placement of $F(a,b)$, then
- **(N1)** $R_{\rm lb}<16L^2$ and $(n-1)R_{\rm lb}<3072L^3$;
- **(N2)** $4\bigl(2h_{\rm lb}(4(n+\Lambda)+1)+\Lambda\bigr)<A$.

Here $m_{\rm lb}=\max(0,\,16KL^2-(n+2))$ and $h_{\rm lb}=2m_{\rm lb}(m_{\rm lb}-1)+1$ (and 0 if $m_{\rm lb}=0$). The lower bounds on $R$ are
- INDUCED_B ($K=4$, $\Lambda=(3m'+2)a+2$, $m'=(b-1)/2$): $R_{\rm lb}=(b-3)/2+a$;
- INDUCED5 ($K=3$, $\Lambda=13$): $R_{\rm lb}=(n-10)+(b-3)/2$.

*Proof.* (N1) follows from $R\ge R_{\rm lb}$.
- **INDUCED_B.** The sites $ia$ and $\mathrm{first\_sum}-ia$ for $1\le i<m'$ are $(b-3)/2$ disjoint pairs, all with the same sum, so $r_s\ge(b-3)/2$. The sites $\mathrm{high},\mathrm{high}+1,\dots,\mathrm{high}+a$ are $a+1$ consecutive integers, so $r_d\ge a$ (`induced_b.realization`).
- **INDUCED5.** By INDUCED5's construction, the columns at offsets 1 and 4 fill layers $0..t$, and those at offsets 0 and 5 fill layers $-s..0$, with $t=(a-3)/2$ and $s=(b-5)/2$. Same-offset sites in consecutive layers differ by 13, which gives $2t+2s=n-10$ pairs. The pairs $(13j,\ 13j'+5)$ with $j,j'\in[-s,0]$ and $j+j'=-s$ are $s+1=(b-3)/2$ pairs, all with the same sum.

For (N2), recall that the $X$-pairs carrying a label are exactly the edges of $G[X]=F(a,b)$ (INDUCED_B, INDUCED5 [paper proof]). $F(a,b)$ has $4+a+b=n+2$ edges, and the single-label pairs are distinct edges. So $m=\sum_c(16L^2-\mathrm{single}_c)_+\ge16KL^2-(n+2)$. With $p\ge m$ we get $h=\max_je_j\ge e_{m-1}\ge2p(m-1)+1\ge h_{\rm lb}$. The largest index is $t=2h$, and its pad has the site $B\cdot2h$, so $H\ge2hB$. Finally $B=4(W+\Lambda)+1\ge4(n+\Lambda)+1$, because the $n$ sites are distinct positive integers and so $W\ge n$. $\square$

$T_4$ and $T_5$ grow with $L$, so (N1) at any $L\le10$ implies (N1) at $L=10$. That condition increases in $b$, and in $a$ at $b=\max(a,\cdot)$. The script's loops stop at its first failure, so they scan a finite range that contains every pair with $L(a,b)\le10$. The pairs that pass (N1) and (N2) at some $L\le10$ are the **candidates**:

| placement | pairs passing (N1) at $L=10$ | candidates | max $a+b$ |
|---|---:|---:|---:|
| INDUCED_B | 309,377 | 3,592 | 1,606 |
| INDUCED5 | 85,386 | 85,386 | 1,286 |

## 3. Exact values [exact computation]

On every candidate the script computes the following.
- $n$, $\Delta$ and the edges of `induced.family(a,b)` on `induced_term2.row`'s sites. It asserts $|E|=n+2$ and $\Delta=3$, and that every edge carries a label.
- $x_c$ and $\mathrm{single}_c$ from the edge labels. These equal INDUCED_TERM2's counts over $X$-pairs, since labelled $X$-pairs are exactly the edges.
- $r_s$ and $r_d$ exactly, from big-integer products of the site polynomial. It asserts $R\ge R_{\rm lb}$ and $R\ge\max_cx_c+1$.
- $m_c$, the indices (`induced_term2.indices`, unchanged) and $H$, exactly as `induced_term2.plan` places the pads.
- The least $L\le10$ at which (1) holds, or "none". When there is one, it asserts that (N1) and (N2) hold there, as the lemma requires.

On every candidate with $n\le60$, the result is asserted equal to `induced_term2.level` / `plan` (unchanged): $L$, $R$, $H$ and the pad counts.

Criterion (2) is then checked at every $L$ with $L(a,b)\le L\le10$, together with $D_c=x_c+m_c<L^4$ (that is, $Q=\varnothing$). The script asserts that the failing levels are a prefix $L(a,b),\dots$ (monotonicity).

| placement | $L(a,b)$ | pairs | $a+b$ range | max $(n-1)R$ | fail (2) at $L(a,b)$ |
|---|---:|---:|---|---:|---:|
| INDUCED_B | 7 | 2 | 10–12 | 143 | 0 |
| INDUCED_B | 8 | 34 | 14–40 | 2,132 | 0 |
| INDUCED_B | 9 | 238 | 28–158 | 36,411 | 0 |
| INDUCED_B | 10 | 1,184 | 56–630 | 591,247 | 0 |
| INDUCED5 | 6 | 29 | 12–28 | 870 | 0 |
| INDUCED5 | 7 | 1,692 | 30–172 | 42,558 | 0 |
| INDUCED5 | 8 | 33,264 | 174–824 | 843,975 | **921** |
| INDUCED5 | 9 | 21,044 | 692–1,042 | 1,350,685 | 0 |
| INDUCED5 | 10 | 29,355 | 872–1,284 | 2,054,715 | 0 |

Two INDUCED5 candidates have no level $\le10$. Every failing pair fails at $L=8$ only, so (2) holds at $L=9,10$. The levels are not monotone in $a+b$, and the $L=8$ and $L=9$ ranges overlap. INDUCED5's levels run lower than INDUCED_B's at equal $a+b$, because its separation clause is weak ($\Lambda=13$) and the vertex clause binds.

## 4. Scope and what stays open

- **[open]** The 921 INDUCED5 level-8 hosts listed as `FAIL` in the log. Criterion (2) fails there in clause 2 only, by between 43 and 74,343 against $3L^6=786{,}432$. A direct replay, as in REACHIND3 §3, is not attempted: these hosts have $|C|\approx n+2m\approx$ 6,500, and REACHIND3's rows at that size took several GB of RSS each, against 900+ hosts. A sharper (G3) bound would settle them, using the exact vertex load inside $X$ in place of $(n-1)(R-2)/3$. In INDUCED_TERM2's rows the measured vertex loads are far below that bound: 158 against 720 for INDUCED5 $F(21,23)$. That bound is not done here. The same pairs at $L=9,10$ pass (2). **Update (P5k):** closed in [REACHIND7.md](REACHIND7.md) [paper proof + exact computation]: with the exact count $N_3(z)$ of additive four-sets of $X$ through $z$, (G3') $V^{*\prime}<\ell^3$ holds on all 921 hosts (max 110,720 < 262,144), so the ordinary stage is idle there too.
- Full-chain reachability from $[1,M]$ (P8h) remains out of scope.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind5.py | cmp - reachind5.log     # 702 s wall, peak RSS 213 MB
```
The script uses only the standard library; NumPy/SciPy are loaded only through `induced_term2`'s imports. It imports `induced_term2`, `induced`, `induced_b` and `induced5` unchanged, with nothing copied. It is deterministic, prints timings on stderr only, refuses to run without assertions, and ends with `ALL CHECKS PASSED`.
