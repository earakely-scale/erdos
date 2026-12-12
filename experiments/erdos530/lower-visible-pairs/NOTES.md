# A divisibility sieve for visible pairs in affine cells

Write $c_0=2/(3\sqrt3)$ for the universal lower coefficient for Erdős #530. For one affine cell, the occupation probability equals the expected number of hits minus the expected number of **visible pairs**: pairs of hits with no hit of the input strictly between them. Conditioning on the two endpoints of a pair leaves the winding of the slope uniform modulo their gap. A winding divisible by the reduced denominator of an intermediate point forces a hit there. This gives the per-pair sieve

$$
\Pr(R>0)\ \ge\ nh-h^2\sum_{a<c}(1-w_{ac})
$$

at every width $0<h\le1$. It is an equality whenever $\operatorname{diam}(A)\,h\le1$. At the classical modulus the coefficient becomes $c_0(1+\omega)$, with $\omega=n^{-2}\sum_{a<c}w_{ac}$, and it improves to $c_0/\sqrt{1-2\omega}$ when the modulus is optimized. Midpoints alone recover the accepted progression surplus exactly.

Under $E(A)=o(n^3)$ every bounded range of denominators contributes $o(n^2)$. More precisely $\omega\le\sqrt{\tau_{\max}}\,(E/n^3)^{1/4}+\tfrac12(E/n^3)^{1/2}$, where $\tau_{\max}$ is the largest divisor count of a gap. Large denominators therefore give no gain on random sparse sets or on the base-three digit sets, both of which have $E=o(n^3)$. Section 7 states what a gain would still require. It also shows, with a middle-energy family from the accepted notes, that models of the whole input cannot supply it. The sieve weight and the energy are invariant under the affine maps, which are the only models of that family. Everything below has a paper proof. The exact checker tests each identity, inequality and example. No result of this note is Lean-checked, although Proposition 4 uses two Lean-checked lemmas from the accepted notes.

## 1. The visible-pair identity

Let $A\subset\mathbb Z$, $|A|=n$, and let $\theta,t$ be independent uniform circle variables. Put $X_a=a\theta+t\bmod1$ and let $R$ count the $a\in A$ with $X_a$ in the arc $[0,h)$, $0<h\le1$. Call such $a$ *hits*. Distinct pairs of phases are independent uniform, so $\mathbb ER=nh$ and each pair hits with probability $h^2$. This is the cell of [lower-beyond §1](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability).

List the hits in increasing order of $a$. A nonempty list of $r$ hits has $r-1$ consecutive pairs, and a pair $a<c$ of hits is consecutive exactly when no point of $A\cap(a,c)$ is hit. Hence

$$
\mathbf 1_{R>0}=R-\#\{\text{visible pairs}\},\qquad
\Pr(R>0)=nh-\sum_{a<c}V_{ac},                                          \tag{1}
$$

with $V_{ac}=\Pr(a,c\text{ hit and no }b\in A\cap(a,c)\text{ hit})$. This is an identity, not a Bonferroni truncation.

## 2. Residue conditioning

Fix $a<c$ in $A$ and put $d=c-a$. For $b\in A\cap(a,c)$ write $(b-a)/d=p/q$ in lowest terms, and let $Q_{ac}$ be the set of these denominators. Each $q\in Q_{ac}$ divides $d$. Let

$$
w_{ac}=\frac1d\#\{u\bmod d:\ q\mid u\text{ for some }q\in Q_{ac}\},
$$

which is also the natural density of the integers having a divisor in $Q_{ac}$, because every lcm of members of $Q_{ac}$ divides $d$. Thus $w_{ac}\le\sum_{q\in Q_{ac}}1/q$, and $w_{ac}=0$ when $a,c$ are adjacent in $A$.

**Theorem 1.** For every $a<c$ and $0<h\le1$,

$$
V_{ac}\le h^2(1-w_{ac}),
$$

with equality when $qh\le1$ for every $q\in Q_{ac}$, in particular when $(c-a)h\le1$. Consequently

$$
\Pr(R>0)\ \ge\ nh-\binom n2h^2+h^2W,\qquad W=\sum_{a<c}w_{ac},     \tag{2}
$$

with equality whenever $\operatorname{diam}(A)\,h\le1$.

**Proof.** *Conditioning.* The map $(\theta,t)\mapsto(X_a,X_c)$ on the torus has Jacobian $\det\begin{pmatrix}a&1\\c&1\end{pmatrix}=-d$. It is therefore $d$-to-one and measure preserving onto the torus. Given $X_a=U$ and $X_c=V$, the preimages are the slopes $\theta_u=(V-U+u)/d\bmod1$ for $u\in\mathbb Z/d$, each with conditional probability $1/d$, and $t=U-a\theta_u$. The *winding* $u$ is defined modulo $d$ because $\theta\mapsto\theta+1$ shifts it by $d$. So, conditional on both endpoints hitting, $(U,V)$ is uniform on $[0,h)^2$ and $u$ is uniform modulo $d$, independent of $(U,V)$.

*Lift and wrapping.* Lift the affine map to the line $\ell_u(x)=U+(x-a)(V-U+u)/d$ over $[a,c]$. It starts at height $U$ and ends at height $V+u$, so it wraps $u$ times around the circle between the endpoints. A point $b$ is hit exactly when $\ell_u(b)$ lies in the sheared strip $\bigcup_{k\in\mathbb Z}[k,k+h)$. With $(b-a)/d=p/q$,

$$
\ell_u(b)=\Bigl(1-\frac pq\Bigr)U+\frac pqV+\frac{pu}q .
$$

The first two terms form a convex combination of $U,V\in[0,h)$, so they lie in $[0,h)$. If $q\mid u$ the last term is an integer, so $b$ is hit. Thus every winding divisible by some $q\in Q_{ac}$ forces a hit strictly between $a$ and $c$, whatever $U,V$ are. Averaging over $u$ gives $V_{ac}\le h^2(1-w_{ac})$.

*Equality.* If $q\nmid u$, then $pu\equiv j\not\equiv0\pmod q$ because $\gcd(p,q)=1$, and $\ell_u(b)\in[j/q,\ j/q+h)\bmod1$. When $qh\le1$ this interval lies inside $[h,1)$, since $j/q\ge1/q\ge h$ and $j/q+h\le(q-1)/q+1/q$. So $b$ is not hit. Hence for $qh\le1$ on all of $Q_{ac}$, $b$ is hit exactly when $q_b\mid u$, and the inequality is an equality. Substituting into (1) proves (2). $\square$

For $h\le1/2$ the winding is the nearest integer to $d\theta$, because $|d\theta-u|=|V-U|<h$. The checker uses this to test the forcing statement slope cell by slope cell. The difference $h^2(1-w_{ac})-V_{ac}\ge0$ is the probability of a non-divisible winding that hits an intermediate point only because the arc is wide ($qh>1$). For a triple with $qh\le1$, Theorem 1 gives $\Pr(b\text{ hit}\mid a,c\text{ hit})=1/q$. This agrees with $P=h^2/q$ from [lower-beyond (1)](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability).

## 3. The Sidon coefficient and the midpoint surplus

As in the accepted notes, label $j$ uses the arc $[j/m,(j+\delta)/m)$ with $\delta=1/2$, so $h=1/(2m)$. A uniform translate of a cyclic Sidon template of size $b$ modulo $m$ then gives a Sidon subset of expected size $b\Pr(R>0)$, by keeping one point per occupied selected label. Ruzsa's template has $b=p-1$, $m=p(p-1)$. The same holds for a finite real input through an injective sum-preserving integer model. [lower-beyond §1](../lower-beyond/NOTES.md#the-cell-and-its-three-point-probability) · [October report, extraction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L210-L404)

Put $\omega=W/n^2\in[0,1/2)$, $h=\lambda/n$ and $b\sim\sqrt m=\sqrt{n/(2\lambda)}$. Then (2) gives

$$
\frac{s(A)}{\sqrt n}\ \ge\ \frac{\lambda-(\tfrac12-\omega)\lambda^2}{\sqrt{2\lambda}}-o(1).   \tag{3}
$$

At the classical $m\sim3n/4$ ($\lambda=2/3$) the right side is $c_0(1+\omega)$. The weight $W$ does not depend on $h$, so the maximum of (3) over $\lambda$ may be taken. It is attained at $\lambda=1/(3/2-3\omega)$ with value $c_0/\sqrt{1-2\omega}$. Primes $p\sim\sqrt{n/(2\lambda)}$ exist by the prime number theorem, as in the accepted notes.

**Midpoints.** $2\in Q_{ac}$ exactly when $(a+c)/2\in A$, and then $w_{ac}\ge1/2$. Hence $W\ge P/2$, where $P$ counts three-term progressions. The gain $c_0\omega\ge P/(3\sqrt3\,n^2)$ is the progression term of [lower-middle-energy (10)](../lower-middle-energy/NOTES.md#5-interpolating-the-two-energy-bounds-on-the-original-input) with a single part $T_1=A$. That term comes from Theorem 5.3 of the October report. The sieve adds every other denominator. A pair with $Q_{ac}=\{2,3\}$ gets $w=2/3$ rather than $1/2$. An input with no progressions can still gain, for example $\{0,1,3\}$ with $w_{03}=1/3$. The weight also combines the denominators through their least common multiples rather than adding them. [October report, Theorem 5.3](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L470-L544)

**Comparison with the triple bound.** [lower-beyond (7)](../lower-beyond/NOTES.md#a-condition-that-turns-triple-hits-into-sidon-points) needs control of the fourth binomial moment, and its surplus bound tends to zero on intervals. Theorem 1 needs no moment beyond the pair weights, and on intervals it is exact (Section 4).

## 4. Exact comparisons

**Intervals.** For $A=\{0,\ldots,n-1\}$ every $e/d$ is available, so $Q_{ac}$ is the set of divisors $q>1$ of $d$. Hence $u$ is caught exactly when $\gcd(u,d)>1$, so

$$
w_{ac}=1-\frac{\varphi(d)}d,\qquad
\Pr(R>0)=nh-h^2\sum_{d=1}^{n-1}(n-d)\frac{\varphi(d)}d\quad\text{for }(n-1)h\le1 .
$$

At $n=4,\ h=1/6$ this is $29/54$, the actual occupation computed in [lower-beyond](../lower-beyond/NOTES.md#the-sharp-finite-occupation-bound-from-three-moments). Since $\sum_{d\le x}\varphi(d)/d=6x/\pi^2+O(\log x)$, at $h=\lambda/n$ with $\lambda\le1$

$$
\Pr(R>0)=\lambda-\frac{3\lambda^2}{\pi^2}+o(1),\qquad \omega\to\frac12-\frac3{\pi^2}=0.19604\ldots
$$

So the actual interval occupation at the classical scale is $2/3-4/(3\pi^2)=0.53157\ldots$, and the certificate coefficient is $0.46035\ldots$. Optimizing (3) gives $c_0\pi/\sqrt6=0.49365\ldots$ at $\lambda=\pi^2/9$. Here $\lambda>1$, so (3) is only a lower bound there. Intervals have energy of order $n^3$, and their gain comes from bounded denominators (Section 5).

**An input with no three-term progression.** $S_3=\{0,1,3,4,9,10,12,13\}$ (base-three digits in $\{0,1\}$) has no midpoints. Still $W=28582/5005$. At $h=1/13$ (so $\operatorname{diam}\cdot h=1$) the exact occupation is $408962/845845$. It exceeds the two-moment value $nh-\binom n2h^2$ by exactly $h^2W=28582/845845$.

**Strictness.** For $A=\{0,1,3\}$ at $h=1/2$ the exact occupation is $7/8$, while (2) gives $5/6$. The pair $(0,3)$ has $qh=3/2>1$, and non-divisible windings hit there. In the checker's random inputs with $\operatorname{diam}\cdot h>1$, (2) is strict in 353 of 359 cases.

## 5. Bounded denominators under small energy

Write $E=E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}$.

**Lemma 2.** For coprime $0<p<q$ let $N_{p,q}=\#\{(a,b,c)\in A^3:q(b-a)=p(c-a)\}$. Then $N_{p,q}\le\sqrt{nE}$. The number $T_q$ of triples $a<b<c$ whose ratio has reduced denominator $q$ satisfies $2T_q+\varphi(q)n=\sum_pN_{p,q}$. Hence $T_q\le\tfrac12\varphi(q)\sqrt{nE}$.

**Proof.** $N_{p,q}$ counts $(q-p)a+pc=qb$. Write $r(s)$ for the number of $(a,c)$ with $(q-p)a+pc=s$. Since $b\mapsto qb$ is injective, Cauchy–Schwarz gives $N_{p,q}^2\le n\sum_sr(s)^2=nE((q-p)A,pA)$. Next, $E(X,Y)=\sum_t r_{X-X}(t)r_{Y-Y}(t)\le\sqrt{E(X)E(Y)}$, and dilation by a nonzero integer preserves energy, so $E((q-p)A,pA)\le E$. Each ordered solution with $a<c$ is a triple of ratio $p/q$, each with $a>c$ is a triple of ratio $(q-p)/q$ read backwards, and $a=c$ forces $b=a$. Summing over the $\varphi(q)$ numerators gives the identity. $\square$

**Theorem 3.** For every integer $Q_0\ge1$,

$$
W\ \le\ \frac{Q_0}2\sqrt{nE}\;+\;\sum_{a<c}\ \sum_{\substack{q\mid c-a\\ q>Q_0}}\frac1q
\ \le\ \frac{Q_0}2\sqrt{nE}+\binom n2\frac{\tau_{\max}}{Q_0+1},              \tag{4}
$$

where $\tau_{\max}$ is the largest divisor count of a positive gap of $A$. Consequently

$$
\omega\ \le\ \sqrt{\tau_{\max}}\Bigl(\frac E{n^3}\Bigr)^{1/4}+\frac12\Bigl(\frac E{n^3}\Bigr)^{1/2}.   \tag{5}
$$

In particular, the denominators $q\le K$ contribute at most $\tfrac K2\sqrt{nE}$ to $W$, which is $o(n^2)$ for each fixed $K$ when $E=o(n^3)$.

**Proof.** Use $w_{ac}\le\sum_{q\in Q_{ac}}1/q$. Split at $Q_0$, and for $q\le Q_0$ count each $q\in Q_{ac}$ by one of its triples. This gives $\sum_{q\le Q_0}T_q/q\le\frac12\sqrt{nE}\sum_{q\le Q_0}\varphi(q)/q$ by Lemma 2. The large $q\in Q_{ac}$ are distinct divisors of $c-a$. For (5) put $\varepsilon=E/n^3$, $x=\sqrt{\tau_{\max}}\,\varepsilon^{-1/4}$ and $Q_0=\lceil x\rceil$. $\square$

The bounded part needs only $E=o(n^3)$. The large part is controlled by divisor counts. If the input has polynomial diameter $D\le n^C$ and $E\le n^{3-\eta}$, then $\tau_{\max}=n^{o(1)}$ and $\omega\to0$.

## 6. Large denominators on specified families

**Random sparse sets.** Let $A$ contain each integer of $[0,M)$ independently with probability $\sigma$. Given $a,c\in A$ with gap $d$, the intermediate positions with denominator $q$ number $\varphi(q)$, and these sets are disjoint for different $q$. Hence the events $q\in Q_{ac}$ are independent, each with probability $1-(1-\sigma)^{\varphi(q)}$. A winding $u$ is caught when some $q\in Q_{ac}$ divides $g=\gcd(u,d)$. Since $\sum_{q\mid g}\varphi(q)=g$,

$$
\mathbb E[w_{ac}\mid c-a=d]=1-\frac1d\sum_{u\bmod d}(1-\sigma)^{\gcd(u,d)-1}.
$$

For an upper bound, use $\Pr(q\in Q_{ac})\le\min(1,\sigma\varphi(q))$ and $\sum_{d<M,\,q\mid d}(M-d)\le M^2/(2q)$, and split at $y=\lfloor1/\sigma\rfloor$:

$$
\frac{\mathbb EW}{\mathbb E\binom n2}\ \le\ \frac{M}{M-1}\,\sigma\bigl(2+\log(1/\sigma)\bigr).
$$

Ordered additive quadruples number $O(M^3)$ with four distinct entries and $O(M^2)$ otherwise, so $\mathbb EE(A)/(\sigma M)^3=O(\sigma+1/(\sigma M))$. When $\sigma\to0$ and $\sigma M\to\infty$, the energy is $o(n^3)$ in expectation and the expected sieve weight is a vanishing fraction of the pairs. At $\sigma=1/24$, $M=960$, the exact ratio is $0.0681$. Large denominators do not help here. The width enters only through the equality case of Theorem 1. At every width $h\le1/\operatorname{diam}(A)$, for instance $h\le1/M$, (2) is an equality for every sample. At the sieve scale $h=\lambda/n$ with $\lambda$ fixed, $\operatorname{diam}(A)\,h\approx\lambda/\sigma\to\infty$ with high probability. There (2) is only a lower bound, and the actual occupation may exceed it through wide-arc hits. We do not estimate that excess.

**Base-three digit sets.** $S_r=\{\sum_{i<r}\varepsilon_i3^i:\varepsilon\in\{0,1\}^r\}$ has $n=2^r$. It has no three-term progression, and $E(S_r)=6^r$ because there are no carries. So $E/n^{5/2}\to\infty$ and $E/n^3=(3/4)^r\to0$, which is the middle range. The exact weights are $\omega=0.0573,\ 0.0892,\ 0.0960,\ 0.0921,\ 0.0824$ for $r=2,\ldots,6$, all from denominators $q\ge3$. The gaps are below $3^r$, so $\log\tau_{\max}=O(r/\log r)$, and (5) gives $\omega(S_r)\to0$. The small-$r$ surplus does not persist.

## 7. What a gain from the sieve would still need

Let $A$ run through a sequence with $E(A)/n^3\to0$. By Theorem 3 the sieve beats $c_0$ by a fixed amount, $\liminf\omega>0$, exactly when some $\epsilon>0$ satisfies the following. For every fixed $K$, eventually

$$
\sum_{a<c}w\bigl(Q_{ac}\cap(K,\infty)\bigr)\ \ge\ \epsilon n^2 .
$$

By (5) this forces $\tau_{\max}\ge(\epsilon^2/4)(n^3/E)^{1/2}$. When $E\le n^{3-\eta}$, gaps with at least $n^{\eta/2-o(1)}$ divisors are needed, so the diameter must be superpolynomial in $n$.

The sieve may be applied to any injective sum-preserving integer model $\Phi(A)$, since a Sidon subset of $\Phi(A)$ pulls back. The weight $W$ depends on the model, and $E(\Phi(A))\ge E(A)$. A model with $E(\Phi(A))\ge\eta n^3$ already gives a gain by the accepted high-energy theorem, applied to $\Phi(A)$; the binary rows of [lower-middle-energy §1](../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family) map onto an interval this way. [Positive-energy theorem](../lower-small-doubling/NOTES.md#3-sets-with-large-additive-energy)

Consider two alternatives for a model $\Phi$ of the whole input, along a subsequence and for fixed $\eta,\epsilon>0$. Either (i) $E(\Phi(A))\ge\eta n^3$, or (ii) for every $K$ the gaps of $\Phi(A)$ carry at least $\epsilon n^2$ total weight from intermediate points of denominator above $K$. An earlier version of this note proposed, as the open step, that every middle-energy sequence has a model meeting (i) or (ii). That is false, by a family already in the accepted notes.

**Proposition 4 (models of the whole input do not suffice).** Let $A_r=B_r\cup G_r$ be the family of [lower-middle-energy §6](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove). Here $B_r$ is a most frequent level of the sum of squared digits among the numbers with $r$ base-16 digits in $\{0,\ldots,7\}$, $H=4^r$ and $G_r=\{0,\ldots,H\}\cup H\{0,\ldots,H\}$. Write $N=|A_r|$. Then $E(A_r)\ge N^{8/3-o(1)}$ and $E(A_r)\le N^{\log_8344+o(1)}$, where $\log_8344=2.8087\ldots$, so $A_r$ is in the middle range. For every injective sum-preserving map $\Phi:A_r\to\mathbb Z$,
$$
E(\Phi(A_r))=E(A_r),\qquad W(\Phi(A_r))=W(A_r)=o(N^2),
$$
and the same holds for the weight above each $K$. So no model of the whole input meets (i) or (ii) along any subsequence. Even so, $s(A_r)/\sqrt N\ge c_0\sqrt2-o(1)$.

**Proof.** *Size and energy.* $n=|B_r|$ satisfies $8^r/(49r+1)\le n\le8^r$ and $|G_r|=2H$. So $N=(1+o(1))n=8^{r+o(r)}$. All of $A_r$ lies in $[0,16^r]$, so $|A_r-A_r|\le2\cdot16^r+1=N^{4/3+o(1)}$. Cauchy–Schwarz on difference representations then gives $E(A_r)\ge N^4/|A_r-A_r|=N^{8/3-o(1)}$. The Lean-checked estimates $E(B_r)\le344^r$ and $E(B\cup G)\le E(B)+4|G|\,|B\cup G|^2$ give $E(A_r)\le344^r+8\cdot4^rN^2=N^{\log_8344+o(1)}$, since $4^r=N^{2/3+o(1)}$. [Lean proof for the energy](../../../ErdosSwarm/Erdos530DigitEnergy.lean)

*Models are affine.* $A_r\subseteq[0,H^2]$ contains $G_r$. So the Lean theorem `eq_affine_of_preservesSums_scaffolding` gives $\Phi(x)=\Phi(0)+sx$ for an integer $s$, and $s\ne0$ because $\Phi$ is injective. [Lean proof for the scaffolding](../../../ErdosSwarm/Erdos530Scaffolding.lean) An injective affine map preserves every additive equality and creates none, so $E(\Phi(A_r))=E(A_r)$. Take $a<c$ in $A_r$ and $b$ between them with $(b-a)/(c-a)=p/q$. The image pair has gap $|s|(c-a)$. Along it, $\Phi(b)$ has ratio $p/q$ if $s>0$, and $(c-b)/(c-a)=(q-p)/q$ if $s<0$. Both have reduced denominator $q$, so $Q_{ac}$ is unchanged. By §2, $w_{ac}$ is the natural density of the integers with a divisor in $Q_{ac}$. So $w_{ac}$ is unchanged as well, although the gap is multiplied by $|s|$. Hence $W$ and each weight above $K$ are the same for $\Phi(A_r)$ as for $A_r$.

*Weight.* The gaps of $A_r$ are at most $16^r$, so the divisor bound gives $\tau_{\max}=16^{o(r)}=N^{o(1)}$. With $E/N^3\le N^{-0.1912+o(1)}$, (5) gives $\omega(A_r)\le N^{-0.0478+o(1)}\to0$.

*Sidon gain.* $s(A_r)\ge s(B_r)\ge(c_0\sqrt2-o(1))\sqrt n$ by the prime-field test, and $n=(1+o(1))N$. [Middle-energy Theorem 4](../lower-middle-energy/NOTES.md#4-a-test-for-general-inputs-over-a-prime-field) $\square$

The checker tests the affine step exactly. Under $x\mapsto c+sx$ with $s=-1,2,-6,12,-60,720$, every $Q_{ac}$ and the energy stay the same on 20 random inputs and on $A_2$. $W$ and its parts above $K\le8$ stay the same in 125 of these cases. The asymptotic statements are paper proofs.

Dilating by a highly divisible $s$ makes $\tau_{\max}$ of the model as large as one likes and leaves $W$ fixed. So divisor-rich gaps are necessary for (ii) by Theorem 3, but far from sufficient. A model of superpolynomial diameter need not help.

**The implication that remains.** It has to be stated for a larger class than models of the whole input. A Sidon subset of a model of a restriction $B\subseteq A$ also pulls back to $A$. If $|B|=(1-o(1))|A|$, a fixed gain on $B$ is a fixed gain on $A$. If only $|B|\ge\alpha|A|$, a coefficient $c$ on $B$ gives $c\sqrt\alpha$ on $A$. The open step for this method is therefore the following. Every middle-energy sequence should have, along a subsequence, restrictions $B$ with $|B|=(1-o(1))|A|$ and injective sum-preserving integer models $\Phi$ of $B$ satisfying (i) or (ii) with $|B|$ in place of $n$, for fixed $\eta$ or $\epsilon$. Proposition 4 shows that $B=A$ cannot be required. On $A_r$ the restriction $B_r$ gains through the prime-field test, a different argument. We do not know whether the sieve gains on any model of $B_r$. Random sparse sets and the digit sets $S_r$ in their given coordinates satisfy neither condition through the sieve.

## Verification and sources

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-visible-pairs/check.py
~~~

The standard-library checker runs in about 15 seconds. It integrates the occupation exactly over slope and translation by the circular-gap method, generalized to any rational width. At $h=1/(2m)$ it agrees with the accepted [`beyond2/triples.py`](../beyond2/triples.py) integrator. It computes every $V_{ac}$ by a second exact integration of interval arithmetic over the translations. Over 60 inputs and 8 widths up to $9/10$ it checks:

- identity (1), 480 times;
- Theorem 1 for 4,288 pairs, with equality whenever $(c-a)h\le1$;
- equality in (2) at $\operatorname{diam}\cdot h\le1$, 121 times.

On 1,522 slope cells it checks that divisible windings force a hit, that other windings hit nothing when $qh\le1$, and that each winding class has mass $h^2/d$. It also checks:

- the interval formula and the value $29/54$;
- the limit of $\omega$ at $n=3000$;
- $W\ge P/2$ on 200 random inputs;
- the digit-set weights, energies and the absence of progressions in them;
- Lemma 2 and (4) on 25 random inputs, 825 checks in all;
- the closed form for random sets, against all $2^9$ subsets of $[0,9)$ with exact weights, and the bound of Section 6 at four densities;
- the invariance of $Q_{ac}$, $W$, its parts above $K$ and $E$ under affine maps (Proposition 4), on 20 random inputs and on $A_2=B_2\cup G_2$.

Sources: the sidon-palomar October report (extraction, Theorem 5.3), Park's independent proof of $c_0$, Bailleul–Riblet (compression and Singer covering) and Phal–Gemini (upper side). The comparison uses the four supplied offline sources and the accepted notes linked above. A broader literature check was not available offline. [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
