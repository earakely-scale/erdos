# Distance to the first exceptional Sidon window

In the Bernoulli example for Erdős #530, the first length-$M$ interval with exactly $\lfloor qM\rfloor$ survivors and a Sidon subset of size at least $(93/100)\sqrt{\lfloor qM\rfloor}$ occurs at distance $\exp(\Theta(\sqrt M))$, almost surely. Here $q=186757/216000$ is the retention probability.

## The first start

Let $\mu$ be `infiniteDeletionLaw delta` with $\delta=1-q$, the law of one infinite mask $\omega$ of independent deletion bits. The set $A(\omega)$ consists of the positive integers whose bit is false, each retained with probability $q$. At integer start $j\ge0$ put $B_{M,j}(\omega)=\{i\in[1,M]\cap\mathbb Z:j+i\in A(\omega)\}$. In a Sidon set, equal pair sums have the same unordered pair of summands, including multiplicities. Translation by $j$ bijects $B_{M,j}(\omega)$ with $A(\omega)\cap[j+1,j+M]$ and preserves the Sidon property in both directions.

**Lean-checked inputs.** On every finite interval the mask follows the independent deletion model used by Phal and Gemini. In the namespace `ErdosSwarm.Erdos530Gap93`, `infiniteDeletionLaw_map_restrict` identifies each finite restriction of $\mu$ with its product law. For almost every mask, `ae_frequently_late_window_not_sidon_bound` gives arbitrarily large lengths with an exceptional window after every prescribed start. We study the distance to the first such window as its length increases. [Phal–Gemini, proof strategy](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L153-L164) · [Infinite deletion law](../../../ErdosSwarm/Erdos530Gap93/InfiniteDeletion.lean) · [Moving-window theorem](../../../ErdosSwarm/Erdos530Gap93/WindowSidon.lean)

For each $M\ge1$ write $b=93/100$, $k=\lfloor qM\rfloor$ and $t=\lceil b\sqrt{k}\rceil$. Let $W_M$ be the least start $j$ satisfying both conditions

$$
|B_{M,j}|=k,\qquad
\exists\,S\subseteq B_{M,j}\ \text{Sidon with }|S|\ge t .
$$

Use $+\infty$ if there is no such start. Define the binary relative entropy, using natural logarithms, by

$$
D(x\Vert q)=x\log(x/q)+(1-x)\log((1-x)/(1-q)).
$$

**Theorem (proved on paper).** Put $a=b\sqrt q$. There is an event $\Omega_0$ of $\mu$-probability one such that for every $\omega\in\Omega_0$, $W_M(\omega)$ is finite for all sufficiently large integer lengths $M$, and

$$
10^{-10} \le
\liminf_{M\to\infty}\frac{\log(1+W_M(\omega))}{\sqrt M}
\le
\limsup_{M\to\infty}\frac{\log(1+W_M(\omega))}{\sqrt M}
\le D(a\Vert q).
\tag{1}
$$

For each $\omega\in\Omega_0$ and every pair of real numbers $0<c<10^{-10}$ and $C>D(a\Vert q)$, there is $M_0(\omega,c,C)$ such that $\exp(c\sqrt M)<W_M(\omega)<\exp(C\sqrt M)$ for every integer $M\ge M_0$. For the lower inequality, apply (1) with an exponent strictly between $c$ and $10^{-10}$ to absorb the $1$ in $1+W_M$. The survivor density $k/M$ differs from $q$ by less than $1/M$.

**Exact computation.** The rational checker below gives $8.62988045\cdot10^{-8}<D(a\Vert q)<8.62988046\cdot10^{-8}$.

**Prescribed Sidon set (proved on paper).** Fix any deterministic sequence of Sidon sets $T_M\subseteq[1,M]\cap\mathbb Z$ with $|T_M|/\sqrt M\to1$. Let $W_M^T$ be the least start for which $|B_{M,j}|=k$ and $|B_{M,j}\cap T_M|\ge t$, with the same $+\infty$ convention. For each such sequence $T$ there is an event $\Omega_T$ of $\mu$-probability one such that, for every $\omega\in\Omega_T$,

$$
\lim_{M\to\infty}\frac{\log(1+W_M^T(\omega))}{\sqrt M}=D(a\Vert q).
\tag{2}
$$

Such a sequence exists. For each large $M$ take the largest prime $r\le\sqrt M-1$. The prime number theorem gives $r/\sqrt M\to1$. A Singer Sidon set modulo $r^2+r+1$ has $r+1$ elements. Representatives in $[1,r^2+r+1]\subseteq[1,M]$ remain Sidon, since an integer sum equality gives a modular one. Use $\{1\}$ at the remaining positive lengths. Equivalently one may use the classical interval bound $h(M)\sim\sqrt M$ stated in the introduction of Bailleul and Riblet, where $h(M)$ is the largest size of a Sidon subset of $\{1,\ldots,M\}$. The October 2026 sidon-palomar report gives the representative construction and contains the earliest proof of the $2/(3\sqrt3)$ lower bound for Erdős #530 in the supplied archive. Park uses the same relative prime-interval estimate to choose the field size. [Bailleul–Riblet, §1 and the Singer lemma](https://arxiv.org/abs/2605.03181) · [October report, interval construction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L188-L195) · [Park, choosing the prime](https://doi.org/10.5281/zenodo.24528338)

## From one-window probability to distance

**Lemma (proved on paper).** For each $M\ge1$ fix a deterministic family of $M$-bit words. Write $r_M$ for the probability that one window belongs to this family and $V_M$ for its first start in the same infinite mask, again taking $+\infty$ if there is no hit. If $r_M>0$ for every sufficiently large $M$, then for $\mu$-almost every mask

$$
\frac{\log(1+V_M)+\log r_M}{\sqrt M}\longrightarrow0 .
\tag{3}
$$

To prove the lower estimate, fix $\varepsilon>0$ and abbreviate $r=r_M$. The number of starts $j\ge0$ with $1+j<e^{-\varepsilon\sqrt M}/r$ is at most $e^{-\varepsilon\sqrt M}/r$. Every translated event has probability $r$, so the union bound gives

$$
\Pr((1+V_M)r<e^{-\varepsilon\sqrt M})\le e^{-\varepsilon\sqrt M}.
$$

For the upper estimate take $J=\lceil e^{\varepsilon\sqrt M}/r\rceil$. The windows at starts $0,M,\ldots,(J-1)M$ use disjoint coordinates. They all miss with probability $(1-r)^J\le e^{-rJ}\le\exp(-e^{\varepsilon\sqrt M})$. On a hit, $V_M\le(J-1)M$, giving $(1+V_M)r\le (M+1)e^{\varepsilon\sqrt M}$. The product law for disjoint blocks of this mask is Lean-checked by `measurePreserving_deletionBlock`. [Disjoint deletion blocks](../../../ErdosSwarm/Erdos530Gap93/DeletionWords.lean)

Both error sequences are summable in $M$. For the first, lengths between $n^2$ and $(n+1)^2-1$ contribute at most $(2n+1)e^{-\varepsilon n}$. The second is smaller for large $M$. The first Borel–Cantelli lemma makes both estimates hold eventually on the same sample. Intersect these probability-one events for $\varepsilon=1,1/2,1/3,\ldots$ and use $\log(M+1)/\sqrt M\to0$ to obtain (3). Only the aligned trials at a fixed length used independence.

## Paper proof for one prescribed Sidon set

Let $s=|T_M|$. At a fixed start the numbers $U$ and $V$ of survivors in $T_M$ and in its complement inside the window are independent binomials with parameters $(s,q)$ and $(M-s,q)$. The one-window probability $r_M^T$ for (2) is exactly

$$
r_M^T=\Pr(U\ge t,\ U+V=k)
=q^k(1-q)^{M-k}\sum_{u=t}^{s}
  {s\choose u}{M-s\choose k-u}.
\tag{4}
$$

A binomial coefficient is zero when its lower index is out of range. Choosing the retained sites on each side gives the two factors. Each resulting $k$-element host has the displayed weight. The Lean theorem `TemplateWindows.prob_jointEvent` gives each feasible summand at every translated start, with deletion parameter $1-q$ and survivor counts $u,k-u$. Distinct feasible counts give disjoint events, so their probabilities add. `TemplateWindows.prob_no_jointEvent` also gives the aligned miss probability for each fixed pair of counts. [Joint survivor counts and aligned trials](../../../ErdosSwarm/Erdos530Gap93/TemplateWindows.lean)

Write $B(n,j;q)$ for the probability of exactly $j$ successes in $n\ge1$ independent trials with success probability $q$. For $0<j<n$ and $x=j/n$,

$$
\frac{e^{-nD(x\Vert q)}}{n+1}
\le B(n,j;q)\le e^{-nD(x\Vert q)}.
\tag{5}
$$

Indeed $B(n,j;q)=B(n,j;x)e^{-nD(x\Vert q)}$. At parameter $x$ the mass at $j$ is maximal, as the ratio of consecutive masses at $\ell+1$ and $\ell$ is $(n-\ell)x/((\ell+1)(1-x))$. The mode has mass between $1/(n+1)$ and $1$. At $j=0,n$ the masses are $(1-q)^n$ and $q^n$, which also satisfy (5) with $0\log0=0$.

Since $k/M\to q$ and $0\le t-b\sqrt{k}<1$, we have $t/\sqrt M\to a$ and hence $t/s\to a$. Also $q<a<1$ because $q<b^2<1$. The expected fraction of $T_M$ that survives is about $0.864616$, while the required fraction tends to about $0.864758$. Eventually $q<t/s<1$. The derivative of $D(x\Vert q)$ is $\log(x(1-q)/(q(1-x)))$, positive for $x>q$. Summing (5) for $U\ge t$ gives

$$
r_M^T\le(s+1)e^{-sD(t/s\Vert q)}.
$$

For the reverse estimate, keep the single term $U=t$ and $V=k-t$ in (4). With $n=M-s$ and $y=(k-t)/n$ one has

$$
y-q=\frac{(k-qM)-(t-qs)}{M-s}=O(M^{-1/2}).
$$

Thus $0<y<1$ eventually, so the term is feasible. Since $D(q\Vert q)=D'(q\Vert q)=0$ and $D''(x\Vert q)=1/(x(1-x))$ is bounded near $q$, we get $nD(y\Vert q)=O(1)$. Independence and the lower half of (5) give

$$
r_M^T\ge
\frac{\exp(-sD(t/s\Vert q)-nD(y\Vert q))}{(s+1)(n+1)}.
$$

Consequently $-\log r_M^T=sD(t/s\Vert q)+O(\log M)$ and $-\log r_M^T/\sqrt M\to D(a\Vert q)$. The exact total $k$ costs at most a polynomial factor at this scale. Equation (3) proves (2).

## Paper proof for an arbitrary Sidon witness

Write $r_M$ for the probability of the one-window event defining $W_M$. On a hit for $T_M$, the set $B_{M,j}\cap T_M$ is Sidon. For the deterministic sequence constructed above, $r_M\ge r_M^T>0$ for all large $M$ and $W_M\le W_M^T$ on every mask. Thus (2) gives eventual finiteness and the upper endpoint of (1).

**Lean-checked one-window bound.** The 93/100 row has $\kappa=q+141/10^6$. The theorem `slack_eq` gives

$$
\Delta=b^2q-\kappa^2=\frac{352382219}{182250000000000}>0.
$$

Since $k\ge qM-1$ and $2^{19}\Delta>b^2$, we have $b^2 k-\kappa^2 M\ge\Delta M-b^2>0$ for $M\ge2^{19}$. A violating Sidon set therefore contains a Sidon subset of exactly $\lceil\kappa\sqrt M\rceil$ points, the row's target. For $M\ge2^{332}$, `prefix_target_prob_lt` bounds the probability of containing that target at start zero by $e^{-\sqrt M/10^{10}}/(M+1)$. Translation preserves the mask law. The companion theorem `ExceptionalWindow.exact_floor_bad_window_prob_lt` applies this bound at **every prescribed start** $j$ to the event with exactly $\lfloor qM\rfloor$ survivors. [Row parameters](../../../ErdosSwarm/Erdos530Gap93/RowParameters.lean) · [Squared slack](../../../ErdosSwarm/Erdos530Gap93/DensitySet.lean) · [Prefix probability](../../../ErdosSwarm/Erdos530Gap93/InfiniteDeletion.lean) · [Exact-floor window theorem](CheckWindowBound.lean)

It follows that $-\log r_M/\sqrt M\ge10^{-10}+\log(M+1)/\sqrt M$ eventually. Apply (3) to this family of exceptional words and intersect its probability-one event with $\Omega_T$ for the sequence above. This proves the lower endpoint on the same event as the upper one, giving (1). The exact exponent for the unrestricted witness remains open here.

**Fixed-size consequence (proved on paper).** The same bounds on the one-window exponent hold for a uniformly sampled $k$-element host. Its probability of containing a violating Sidon subset is $r_M/B(M,k;q)$ by the equal-mass identity `FixedSize.prob_survivors_mem_mul_choose`. At $x=k/M=q+O(1/M)$, (5) and the Taylor estimate at $q$ give $-\log B(M,k;q)=O(\log M)$, which vanishes after division by $\sqrt M$. [Fixed-size equal-mass identity](../../../ErdosSwarm/Erdos530Gap93/FixedSize.lean)

## Exact checks

From the repository root run

~~~bash
set -eo pipefail
dir=experiments/erdos530/exceptional-window-distance
python3 -B "$dir/check.py" | cmp "$dir/check.log" -
scripts/check.sh
lake env lean -DwarningAsError=true "$dir/CheckWindowBound.lean"
~~~

The checker enumerates all $\sum_{M=0}^8 4^M=87{,}381$ choices of a template and a survivor mask through length eight. It verifies the product of binomial coefficients in (4) for each pair of counts, including infeasible counts. A separate stream enumeration checks independence on disjoint windows and the union bound on overlapping windows at four retention parameters. For example, writing $1$ for a survivor, in four fair bits the word $10$ occurs at one or more of the three possible starts with probability $11/16$ and is absent at both aligned starts with probability $9/16$. [Exact checker](check.py) · [Expected output](check.log)

For the numerical endpoint the checker encloses $a$ between adjacent multiples of $10^{-24}$ by integer square root. Monotonicity of $D$ gives the outer interval. For each logarithm at those rational endpoints it puts $z=(x-1)/(x+1)$ and evaluates $2\sum_{j=0}^{3}z^{2j+1}/(2j+1)$ with error at most $2|z|^9/(9(1-z^2))$, by summing the geometric majorant for the tail. All enclosure arithmetic is rational.

Equations (1)–(5) have paper proofs here. The Lean example checks the translated one-window bound and pins its axioms. The finite enumerations and entropy enclosure are exact computations. The literature comparison used the offline sources cited above.
