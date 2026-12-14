# The fourth-moment condition fails in the open energy range; a per-triple condition survives

The conditional coefficient $349\sqrt3/1458\approx0.4146$ in lower-beyond needs $F\le T/4$ at the classical load. More generally, its inequality (7) gives a gain from any uniform bound on $F/T^2$. Here $T$ and $F$ are the third and fourth binomial moments of one affine cell. Intervals already violate the condition, but intervals have positive additive energy and are covered by the positive-energy theorem. [Condition (7) and the interval example](../lower-beyond/NOTES.md#a-condition-that-turns-triple-hits-into-sidon-points)

This note shows the following.

1. **Counterexample in the open range (Proposition 1).** The explicit rows family of lower-low-energy §4 has middle energy: $E(A)/N^3\to0$ and $E(A)/N^{5/2}\to\infty$. On it, $T$ stays bounded while $F\ge(\lambda^2/24+o(1))k^2\to\infty$. Thus $F\le T/4$ fails, by exact certified bounds for $2\le k\le30$ and asymptotically for all large $k$. The Jensen gain $3T^2/(3T+4F)$ in (7) tends to zero. No reduction to $E(A)\le\eta N^3$ can rescue the condition as stated.
2. **What survives (Lemmas 1–2, Corollary 3).** A truncated version of (7) together with a per-triple Markov bound gives a weaker sufficient condition. It asks that triples carrying a fixed share of the triple mass have bounded **conditional excess** $\mathbb E[R-3\mid\text{the triple hits}]$. On the rows family this certifies a surplus $\mathbb E G(R)\ge 2/81-o(1)$, a coefficient gain of $\sqrt3/81\approx0.0214$, where the $F$ route gives $0$.
3. **Subsequent result.** Sparse subsets of short intervals disprove the uniform per-triple condition in §3, even on positive-density restrictions. The sharp conditional-mean estimate gives coefficient $59\sqrt3/243$ on the separated rows. [Counterexample and proof](../lower-triple/NOTES.md)

Status: Proposition 1, Lemmas 1–2 and Corollary 3 are paper proofs. Every displayed constant and the finite bounds are checked by exact rational arithmetic in [check.py](check.py). The closing paragraph on forced fourth points is a heuristic and is not proved.

## Setting

We use the notation of lower-beyond. Here $A\subset\mathbb Z$ with $|A|=n$, and $\theta,t$ are independent uniform circle variables. $R$ counts the $a\in A$ with $a\theta+t\bmod1$ in a specified arc of length $h$. Then $\mu=\mathbb ER=nh$, $V=\mathbb E\binom R2=\binom n2h^2$, $T=\mathbb E\binom R3$ and $F=\mathbb E\binom R4$. With $G(0)=0$ and $G(r)=(r-1)(r-2)/2=(3/r)\binom r3$ for $r\ge1$,

$$
\Pr(R>0)=\mu-V+\mathbb EG(R).
$$

At the classical parameters ($m\sim3n/4$ Singer moduli, half-width retention, $h=1/(2m)$, $\lambda=nh\to2/3$) we have $\mu-V\to4/9$ and $b/\sqrt n\to\sqrt3/2$. So any $\mathbb EG(R)\ge\varepsilon$ uniformly over the inputs considered gives the coefficient $2/(3\sqrt3)+(\sqrt3/2)\varepsilon-o(1)$. [The cell and its three-point probability](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability)

For a triple $\tau\subset A$ write $P(\tau)=\Pr(\tau\subset\text{cell})$ and $D(\tau)=\sum_{d\in A\setminus\tau}\Pr(\tau\cup\{d\}\subset\text{cell})$. Then $T=\sum_\tau P(\tau)$, and counting each $4$-set from its four triples gives $\sum_\tau D(\tau)=4F$. When $P(\tau)>0$, the conditional excess is $D(\tau)/P(\tau)=\mathbb E[R-3\mid\tau\subset\text{cell}]$.

## 1. The rows family violates the condition

Take $L=k^3$, $N=kL=k^4$, $B=N^3$ and

$$
A=\{B^i+j:\ 1\le i\le k,\ 0\le j<L\}.
$$

Lower-low-energy §4 computes $E(A)=e(L)(2k^2-k)$ with $e(L)=(2L^3+L)/3$. Hence $E(A)/N^3\sim4/(3k)\to0$ and $E(A)/N^{5/2}\sim4k/3\to\infty$, so the family lies outside both the positive-energy and the low-energy theorems. The checker recomputes $E(A)$ by brute force at $k=2,3$. The same section couples $\theta$ to independent uniform $\Theta,V_1,\ldots,V_k$ so that every phase $(B^i+j)\theta$ lies within circle distance $\varepsilon=L/B$ of $j\Theta+V_i$. [Rows family, energy and coupling](../lower-low-energy/NOTES.md#4-a-one-slope-poisson-limit-with-divergent-fourth-order-error)

**Proposition 1.** For every $0<h\le1/2$, with $S(L)=\sum_{q=2}^{L-1}\frac{\varphi(q)}q\sum_{1\le j\le(L-1)/q}(L-jq)\le L^2\ln L$,

$$
F\ \ge\ k\binom L4\frac{h^2}{L-1},\qquad
T\ \le\ \binom N3(h+2\varepsilon)^3+k\binom L3h^3+kh^2S(L).
$$

With $Nh=\lambda$ fixed, $F\ge(\lambda^2/24+o(1))k^2$ and $T\le\lambda^3/6+O(\log k/k)$.

*Proof of the bound on $F$.* Fix a row $i$. If $|\theta|<h/(L-1)$ as a circle variable, its $L$ phases lie in an arc of length $(L-1)|\theta|$. Given $\theta$, the uniform shift $t$ puts that arc inside the cell with probability $h-(L-1)|\theta|$. Integrating over $\theta$ gives $\Pr(\text{row }i\subset\text{cell})\ge h^2/(L-1)$. On this event all $\binom L4$ four-subsets of the row hit, and the $k$ rows are disjoint. The checker compares $h^2/(L-1)$ with exact triple probabilities from lower-beyond (1) for every triple of $[0,L)$, $L\le11$. There is equality at $L=3$.

*Proof of the bound on $T$.* For a triple inside one row, lower-beyond (3) gives $P\le h^3+h^2/q$, with $q$ the primitive span. The sum of $1/q$ over the triples of an interval is $S(L)$, as in the interval computation of lower-beyond. The checker confirms this against brute force for $L\le40$. Bounding the inner sum by $L^2/q$ gives $S(L)\le L^2\sum_{q<L}1/q$. A triple that meets at least two rows lies in the cell only if its coupled phases lie in an arc of length $h+2\varepsilon$. In the coupled model, two phases of one row are jointly uniform on the torus as $(\Theta,V_i)$ varies, and other rows add independent uniform shifts $V_{i'}$. So each such triple has probability at most $(h+2\varepsilon)^3$. $\square$

At the classical modulus $m=\lceil3N/4\rceil$, $h=1/(2m)$, exact rational evaluation gives:

| $k$ | $N$ | $T\le$ | $F\ge$ | $3T^2/(3T+4F)\le$ |
|---:|---:|---:|---:|---:|
| 2 | 16 | 0.11871 | 0.0347 | 0.30440 |
| 3 | 81 | 0.14002 | 0.1361 | 0.10808 |
| 10 | 10,000 | 0.12402 | 1.8426 | 0.00626 |
| 20 | 160,000 | 0.10062 | 7.4028 | 0.00103 |
| 30 | 810,000 | 0.08899 | 16.6636 | 0.00036 |

The certified inequality $F>T/4$ holds at every $2\le k\le30$. For large $k$ the asymptotics in Proposition 1 give $F/T\to\infty$ and $3T^2/(3T+4F)=O(1/k^2)$. Fourth-moment mass of order $k^2$ comes from the rare collapse of a whole row, an event of probability about $h^2/L$ carrying $\binom L4$ four-sets. Triples inside one row carry at most $k\binom L3h^3+kh^2S(L)=O(\log k/k)$ of the triple mass. The surplus itself is not small on this family. Since $\mu$ and $V$ are exact, the accepted total-variation limit to $\mathrm{Pois}(\lambda)$ gives $\mathbb EG(R)\to1-e^{-\lambda}-\lambda+\lambda^2/2=0.0421384\ldots$ at $\lambda=2/3$.

The family itself has $s(A)\ge(1-o(1))\sqrt N$ by a sum-preserving bijection onto $[N]$, as lower-low-energy §4 notes. It refutes the method's condition, not the target bound.

## 2. What survives: a per-triple condition

**Lemma 1 (truncated surplus).** For any law of $R$ on $\{0,\ldots,n\}$ and any $K\ge3$, put $T_K=\mathbb E[\binom R3;R\le K]$ and $F_K=\mathbb E[\binom R4;R\le K]$. Then

$$
\mathbb EG(R)\ \ge\ \mathbb E[G(R);3\le R\le K]\ \ge\ \max\Bigl\{\frac{3T_K}{K},\ \frac{3T_K^2}{3T_K+4F_K}\Bigr\}.
$$

*Proof.* $G\ge0$ vanishes at $0,1,2$, and $G(r)=(3/r)\binom r3\ge(3/K)\binom r3$ for $3\le r\le K$. For the second bound, weight $r\le K$ by $\binom r3/T_K$. The identity $r\binom r3=3\binom r3+4\binom r4$ makes the weighted mean $3+4F_K/T_K$, and Jensen's inequality for $1/r$ finishes as in (7). $\square$

**Lemma 2 (per-triple Markov).** For every input and every $K\ge3$, the heavy-cell triple mass $H_K=\mathbb E[\binom R3;R>K]$ satisfies

$$
H_K\le\sum_\tau\min\Bigl\{P(\tau),\frac{D(\tau)}{K-2}\Bigr\},\qquad
T_K=T-H_K\ge\sum_\tau\Bigl(P(\tau)-\frac{D(\tau)}{K-2}\Bigr)_+ .
$$

*Proof.* $H_K=\sum_\tau\Pr(\tau\subset\text{cell},R>K)$. On $\{\tau\subset\text{cell}\}$, $R-3$ counts the hits outside $\tau$, so $R>K$ forces this count to be at least $K-2$. Markov's inequality on that event bounds the term by $\mathbb E[(R-3)\mathbf1_{\tau\subset\text{cell}}]/(K-2)=D(\tau)/(K-2)$. $\square$

The global average of the conditional excess under the weights $P(\tau)/T$ is $4F/T$. The bound $H_K\le4F/(K-2)$, and with it condition (7), uses only this average. Lemma 2 instead discards the few triples whose hits occur in collapses.

**Corollary 3.** Suppose a set $\mathcal T$ of triples has $\sum_{\tau\in\mathcal T}P(\tau)\ge\tau_0$ and $D(\tau)\le C\,P(\tau)$ for every $\tau\in\mathcal T$. Then for every $K\ge3$,

$$
\mathbb EG(R)\ \ge\ \frac{3\tau_0}K\Bigl(1-\frac C{K-2}\Bigr).
$$

At the classical parameters the Sidon coefficient is at least $2/(3\sqrt3)+(\sqrt3/2)\max_K\frac{3\tau_0}K(1-\frac C{K-2})-o(1)$. Lower-beyond (3) gives $P(\tau)\ge(25/27)h^3$ for every triple. So it suffices that at least $c\,n^3$ triples have conditional excess at most $C$, which gives $\tau_0\ge(25/27)c\lambda^3+o(1)$.

**The rows family satisfies Corollary 3 with $C=\lambda+o(1)$.** Take $\mathcal T$ to be the triples in three distinct rows. Their share of all triples is $(1-1/k)(1-2/k)\to1$. In the coupled model, every $4$-set containing such a triple has probability exactly $\ell^4$ for an arc of length $\ell$. This holds both for a fourth point in a new row and for one sharing a row with a point of $\tau$, by the joint uniformity used above. Comparing arcs of length $h\pm2\varepsilon$ gives $P(\tau)\ge(h-2\varepsilon)^3$ and $D(\tau)\le(N-3)(h+2\varepsilon)^4$, so

$$
T_K\ \ge\ \binom k3L^3\Bigl[(h-2\varepsilon)^3-\frac{(N-3)(h+2\varepsilon)^4}{K-2}\Bigr]
\ \to\ \frac{\lambda^3}6\Bigl(1-\frac\lambda{K-2}\Bigr).
$$

The best choice is $K=4$, which gives $\mathbb EG(R)\ge\frac34T_4\to\frac34\cdot\frac4{81}\cdot\frac23=\frac2{81}$ at $\lambda=2/3$. The coefficient gain is $(\sqrt3/2)(2/81)=\sqrt3/81\approx0.02138$. The checker evaluates the finite bound exactly. With the best $K$ in $3\le K\le8$ it gives gains $0.00442,\ 0.01540,\ 0.01929,\ 0.02075$ at $k=3,10,30,100$. The bound is increasing in $k$, and $K=4$ is best for $k\ge10$.

For comparison, intervals have $F=\Omega(n)$, yet the true interval occupation tends to $2/3-4/(3\pi^2)$. Thus $\mathbb EG(R)\to2/9-4/(3\pi^2)=0.08713\ldots$. [Interval occupation limit](../lower-fixed-moments/NOTES.md)

## 3. The proposed uniform condition

Combined with the positive-energy theorem, the following claim would give an unconditional constant above $2/(3\sqrt3)$. Fix $\eta>0$. At the classical parameters, are there $c,C>0$ such that every input with $E(A)\le\eta N^3$ has at least $cN^3$ triples with conditional excess $D(\tau)/P(\tau)\le C$? [Positive-energy and low-energy theorems](../lower-low-energy/NOTES.md)

*Heuristic, not proved.* A fourth point $d$ contributes more than about $h$ to the conditional excess of $\tau$ only when $\tau\cup\{d\}$ hits with probability well above $h\,P(\tau)$. As in the derivation of (1), this needs a linear relation of small height among the gaps of $\tau\cup\{d\}$. A bounded number of such forced points per triple keeps its excess bounded. The rows family shows that the total mass of these relations ($F$) can diverge while sitting on a vanishing share of triples. The question is whether a middle-energy input can give **most** triples unboundedly many forced fourth points. Additive quadruples $a+b=c+d$ are one such relation type, and $E(A)\le\eta N^3$ limits them. A proof would also have to control the other small-height relations, which energy does not.

## Verification

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-fourth/check.py
~~~

It takes about 10 seconds and prints `ALL PASS (8 checks)`. It checks:

- Lemma 1 and the occupation identity on 3,933 random exact laws.
- The row-collapse bound against exact triple probabilities, in 27,521 cases.
- The rows-family energy by brute force.
- The interval sum $S(L)$, against brute force and its bound.
- The certified table above for $2\le k\le30$.
- Lemma 2 and $\sum_\tau D(\tau)=4F$ on 600 random finite joint laws of hit indicators.
- The certified rows-family surplus in Corollary 3.
- The constants $2/(3\sqrt3)$, $349\sqrt3/1458$, $1-e^{-2/3}-2/3+2/9$ and $\Pr(\mathrm{Pois}(2/3)=3)$.

[Checker](check.py) · [Accepted triple formula and moment bounds](../lower-beyond/check.py)
