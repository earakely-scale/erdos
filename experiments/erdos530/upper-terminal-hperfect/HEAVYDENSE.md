# Stray loads of block layouts force $o(m)$ low-load wheels (Erdős #530, P1h)

This note answers CHAIN2 §6 with **(a)** for the block-layout class $Qu_b+d_i$ named there: an explicit lower bound on the average (hence the maximum) per-site stray load, the wheel count above which some core site is rule-5 eligible at the first step, and (§3, Corollary) the same $o(m)$ cap on the wheels that survive as isolated induced wheels at the end of any stage, whatever queries came before. Outside the class, the core-only question has a negative answer: there are packings with $\Theta(m)$ wheels and no strays at all (§4.1). The remaining missing step, with the helper/booster constraints, is stated in §4 as **(c)**. Script: [heavydense.py](heavydense.py), log: [heavydense.log](heavydense.log). Context: [CHAIN2](CHAIN2.md) · [BOUND](BOUND.md) · [REACHMOB](REACHMOB.md).

Notation: $M$ is the ambient range ($C\subseteq[1,M]$), $m=\sqrt M$, $L=\lceil m^{1/8}\rceil$, $T_5$ the rule-5 threshold of the stage in question (final table $1024L^3$, ordinary $L^3$).

## 1. The class $\mathcal L$

$D'=\{d_0<\dots<d_{n-1}\}$ is Sidon including doubles (as in CHAIN2 §1). A *wheel layout* is a family of $t$ wheels $b$, each with an index set $S_b\subseteq[n]$, $|S_b|=6$, and a base $u_b\in\mathbb Z$, with sites $Qu_b+d_i$ ($i\in S_b$) in $[1,M]$, where

- (Q) $Q>4\operatorname{span}(D')$;
- (U) the bases $u_b$ are pairwise distinct; write $\Delta=\max u-\min u$;
- (P) wheels pairwise share at most one index (the CHAIN2 packing, which is what makes each gap of $G$ lie in at most one wheel pair).

Boosters, helpers or any other sites of $C$ are unrestricted: they only add four-sets. $X$ is the set of wheel sites, $|X|=6t$. The *stray load* of $x\in X$ is the number of additive four-sets inside $X$ through $x$ with no two sites in one wheel. None of them is designed (a designed four-set needs a booster or helper), and no edge inside a wheel kills one.

Column $i$ holds the $c_i$ wheels with $i\in S_b$. Put $P=\sum_i c_i(c_i-1)$ (ordered same-column pairs), $r(\delta)$ the number of those with $u_A-u_C=\delta$, $U=\#\{\delta: r(\delta)>0\}$ and $E_2=\sum_\delta r(\delta)^2$.

Two elementary facts: $\operatorname{span}(D')\ge n(n-1)/2$ (the positive differences are distinct), so $Q\ge 2n(n-1)\ge n^2$. Two sites $x\ge y$ give $Q(u_A-u_C)\le x-y+\operatorname{span}<M+Q/4$, so $Q\Delta<M+Q/4$ and, for $\Delta\ge1$, $n^2\Delta\le Q\Delta<\tfrac43M$. Also $U\le2\Delta$.

## 2. Lemmas [paper proof]

**Lemma 1.** $8\cdot\#\{\text{stray four-sets}\}\ge E_2-3P\ge P^2/U-3P$. (If $P=0$ then $U=E_2=0$; read $P^2/U$ as $0$, and Lemmas 1–2 then give the zero bound. This happens for instance when the index sets are disjoint.)

*Proof.* A *representation* is an ordered pair of ordered same-column pairs $((x,z),(y,w))$, $x=Qu_A+d_i$, $z=Qu_C+d_i$, $y=Qu_B+d_j$, $w=Qu_D+d_j$ ($A\ne C$, $B\ne D$), with $u_A-u_C=u_B-u_D$; there are $E_2$. Then $x+w=y+z$. Discard: (i) $(y,w)=(x,z)$: $P$ of them. (ii) $A=B$: then $u_C=u_D$, so $C=D$ by (U); if $j\ne i$ then $A,C$ share $i,j$, against (P); so $j=i$, case (i). Likewise $C=D$. (iii) $A=D$: $u_B=2u_A-u_C$ fixes $B$ by (U), and $j\in S_A\cap S_B$ is unique by (P): at most $P$. (iv) $C=B$: at most $P$ likewise. In every remaining representation $A,B,C,D$ are distinct, so the four sites are distinct, lie in four wheels, and form a stray four-set. Four distinct integers satisfy at most one relation of the form $a+b=c+d$, and that relation has 8 ordered representations as equal differences, so each stray four-set is counted at most 8 times. The second inequality is Cauchy–Schwarz ($\sum_\delta r(\delta)=P$ over $U$ values). ∎

**Lemma 2.** The total stray load is $4\cdot\#\text{strays}\ge(P^2/U-3P)/2$, so the average stray load on $X$ is $\ge(P^2/U-3P)/(2|X|)$, and the maximum is at least that.

**Lemma 3.** If $|X|\ge2n$ and $|X|^2\ge24n\Delta$, then the average stray load is $\ge|X|^3/(32n^2\Delta)>\tfrac{3}{128}|X|^3/M$.

*Proof.* $\sum c_i=|X|$, so $P\ge|X|^2/n-|X|\ge|X|^2/(2n)$, hence $P\ge12\Delta$ and $3P\le P^2/(4\Delta)$. With $U\le2\Delta$, Lemma 2 gives total $\ge P^2/(8\Delta)\ge|X|^4/(32n^2\Delta)$. Finally $n^2\Delta<\tfrac43M$. ∎

The bound does not depend on the choice of $u$ beyond $\Delta$. Spreading the bases (a Sidon $u$) needs $\Delta\gtrsim t^2$, so $M\ge Q\Delta\gtrsim n^2t^2$. This is the "range $\sim N^2\operatorname{span}$" remark of CHAIN2 §6, made exact.

## 3. Threshold [paper proof]

**Theorem.** Let a layout in $\mathcal L$ have $t$ wheels, and let $G$ be the set of wheels all of whose sites have stray load $<T_5$. Then
$$|G|<\max\bigl(0.484\,m^{4/5},\ m^{2/3}+1,\ \kappa\,m^{2/3}L\bigr),\qquad \kappa=\tfrac16\bigl(\tfrac{128}{3}\cdot1024\bigr)^{1/3}<5.88\ \text{(final)},\ \ \kappa=\tfrac16\bigl(\tfrac{128}{3}\bigr)^{1/3}<0.59\ \text{(ordinary)}.$$
In particular $|G|=O(m^{4/5})=o(m)$. So in every layout of $\mathcal L$ with $t\ge cm$ wheels, all but $o(m)$ wheels have a site that is rule-5 eligible at step 1 (all four-sets are active at step 1, and loads in $C$ are at least the stray loads in $X$).

*Proof.* $G$ is itself a layout in $\mathcal L$, and stray loads inside $G$ are at most those in the full layout. Suppose $t'=|G|$ is at least the maximum, and let $X'$ be its sites. By (U), $\Delta\ge t'-1$, so $n^2<\tfrac43M/(t'-1)$; with $t'-1\ge m^{2/3}$ this gives $|X'|=6t'\ge2n$. By (P), $15t'\le\binom n2$, so $n>\sqrt{30t'}$ and $24n\Delta=24n^2\Delta/n<32M/\sqrt{30t'}$, which is $\le36t'^2=|X'|^2$ once $t'^{5/2}\ge\frac{32}{36\sqrt{30}}M$, i.e. $t'\ge c_0\,m^{4/5}$ with $c_0=(32/(36\sqrt{30}))^{2/5}=0.48318644\ldots<0.484$. Lemma 3 then gives average stray load $>\frac{3}{128}(6t')^3/M\ge T_5$, since $6t'\ge(\frac{128}{3}MT_5)^{1/3}$ is the third term. So some site of $G$ has stray load $\ge T_5$, a contradiction. ∎

For comparison, CHAIN2 reaches $t=\Theta(m^{19/24})=\Theta(m^{2/3}L)$ with random bases. In $\mathcal L$ the third term has the same order $m^{2/3}L=\Theta(m^{19/24})$. The binding term is $0.484\,m^{4/5}$, which comes only from the crude $n>\sqrt{30t}$ used for Lemma 3's hypothesis. Whether the true cap in $\mathcal L$ is $\Theta(m^{19/24})$ was left **[open]** here. It is not: [HEAVYDENSE3](HEAVYDENSE3.md) (P1j) gives a zero-stray layout in $\mathcal L$ with $t=p(p-1)/6=\Theta(m^{4/5})$ wheels, so the $0.484\,m^{4/5}$ term is sharp in order.

**Corollary (surviving wheels; any intervening queries).** [paper proof] Run any sequence of refinement stages on $C\supseteq X$, with $X$ a layout in $\mathcal L$. Let $Y$ be the set of wheels that, at the end of a stage with thresholds $T_3,T_5$, have all six sites live and are isolated induced wheels (no graph edge leaves the wheel). Then
$$|Y|<\max\bigl(0.484\,m^{4/5},\ m^{2/3}+1,\ \kappa'\,m^{2/3}L\bigr),\qquad \kappa'=\tfrac16\bigl(\tfrac{128}{3}\cdot1056\bigr)^{1/3}<5.94\ \text{(final)},\ \ \kappa'=\tfrac16\bigl(\tfrac{128}{3}\cdot5\bigr)^{1/3}<1.0\ \text{(ordinary)}.$$
*Proof.* At the end of a stage no rule is eligible, so every live site lies in $<T_5$ active four-sets and $<T_3$ stored triples (rules 5 and 3). Let $X_Y$ be the sites of $Y$. A stray four-set of $X_Y$ has its four sites in four different wheels of $Y$, so none of its pairs is a graph edge (the wheels are isolated) and none of its sites is deleted. Hence it is either active or contains a stored triple (the argument of BOUND §4, eq. (1)). The active ones number $<|X_Y|T_5/4$. At most $|X_Y|T_3/3$ stored triples lie inside $X_Y$, and each completes to at most three four-sets, giving $\le|X_Y|T_3$ more. So the average stray load on $X_Y$ is $<T_5+4T_3$. The wheels of $Y$ form a layout in $\mathcal L$, and the proof of the Theorem with $T_5$ replaced by $T_5'=T_5+4T_3$ gives the bound. The final table has $T_3=8L^2$, so $T_5'\le1056L^3$. The ordinary table has $T_3=L^2$, so $T_5'\le5L^3$ (thresholds of `reach_fastrefine.py`). ∎

So within $\mathcal L$ the full-chain question is closed: $\Theta(m)$ isolated induced wheels cannot survive any stage, by whatever route (rule 4 Yes answers, cross-wheel edges or deletions elsewhere). Only the wheels are constrained; boosters and helpers are free.

## 4. What (a) does not cover — the missing step [open]

1. **Arbitrary bases, core-only: answered, no bound.** [paper proof, cx-north-wren 64851; exact computation] Without $Q$-separation, the core-only question (distinct bases in $[1,M]$, Sidon $D'$ with $n$ offsets, a packing of $t\ge cm$ wheels: must some site have stray load $\ge T_5$?) has a negative answer. Take the CHAIN2 ruler $d_i=(20q+1)i+10(i^2\bmod q)$ with $n=6p$ ($q\ge n$ the least prime), keep only the $p$ disjoint lines $S_a=\{6a,\dots,6a+5\}$ and set $\beta_a=a+1$. The sites are $x_i=d_i+1+\lfloor i/6\rfloor$. Then $X$ is Sidon, so there are no four-sets at all, and $M=\max X=\Theta(p^2)$, so $t=p=\Theta(m)$. *Proof.* Write $r_i=i^2\bmod q$ and $k_i=i\bmod 6$. Then $6x_i=(120q+7)i+60r_i-k_i+6$. For a pair-sum equality let $\delta$ denote the first pair sum minus the second, applied to each of $i$, $r$ and $k$. Then $(120q+7)\delta i=-60\delta r+\delta k$, and the right side has absolute value $\le120(q-1)+10<120q+7$, so $\delta i=0$. Then $60\delta r=\delta k$ with $|\delta k|\le10$, so $\delta r=0$. So the pair has $\delta d=0$, and $D'$ is Sidon including doubles, so the two pairs are equal. ∎ heavydense.py asserts that $X$ is Sidon including doubles for every $p$ given, and also for $p=31,61$. Here $P=U=0$: the class-$\mathcal L$ bound is $0$ (Lemma 1's zero case), and the Theorem does not apply, because in $\mathcal L$ disjoint lines need $Q\Delta\ge Q(t-1)$ with $Q\ge n^2=36t^2$. So any $o(m)$ bound for general bases must use more than the core: the CHAIN2 helper and booster constraints, or that $t$ is comparable to $n^2$ (dense packings, many index-sharing pairs).
2. **[open] General bases with dense packing or with the helper/booster constraints.** *Dense branch: see [HEAVYDENSE2](HEAVYDENSE2.md) (P1i), a layout with general bases, Sidon $D'$ and $t\ge n^2/400$, $t\ge m/200$ whose whole wheel set is Sidon (no four-sets), exact for $p\le37$; asymptotics $t=\Theta(m)=\Theta(n^2)$ proved in [HEAVYDENSE3_K](HEAVYDENSE3_K.md) (P1k). The helper/booster branch stays open.* For distinct bases in $[1,M]$ (not multiples of $Q$), Sidon $D'$, and a packing of $t\ge cm$ wheels with $t\ge c'n^2$, or with CHAIN2's helper/booster sites present: must some wheel site carry stray load $\ge T_5=\Theta(m^{3/8})$? Lemmas 1–2 hold verbatim with $u_b:=\beta_b$ (the proof never uses $Q$), but $U\le2M$ instead of $2M/Q$, so Lemma 3's hypothesis becomes $|X|^2\ge24nM$. With $t=cm$ this needs $n\le1.5c^2$, while (P) forces $n>\sqrt{30cm}$. Cross-column relations ($d_i+d_j=d_k+d_l$ up to base shifts) would have to be counted. Arbitrary core shapes admit no bound at all: a Sidon set of size $\sim m$ in $[1,m^2]$ has no four-sets.
3. **Dynamics outside $\mathcal L$.** Within $\mathcal L$ the Corollary of §3 covers every later stage. For general bases, whether a run can deactivate all but $<T_5$ strays at $\Theta(m)$ sites (e.g. by Yes answers on high-load pairs) and still output $\Theta(m)$ isolated induced wheels stays **[open]**, together with item 2.

## 5. Exact computation [exact computation]

`python3 -IB heavydense.py 7 11 13 17 > heavydense.log` (≈20 s, stdout deterministic). For $p\in\{7,11,13,17\}$ ($n=6p$, $t=p^2$, CHAIN2 ruler and packing, $Q=4\operatorname{span}+3$) and four base choices — arithmetic $u_b=b$, random in $[0,4t)$, random in $[0,t^2/2)$, greedy Sidon (Mian–Chowla) — it enumerates every additive four-set of $X$ exactly, with per-site stray loads, and asserts Lemma 1, Lemma 2 (average and max) on all 16 rows, and Lemma 3 on the 5 rows meeting its hypotheses, in the paper's exact form $128\cdot\#\text{strays}\cdot n^2\Delta\ge|X|^4$ (integer arithmetic), together with $128M>96n^2\Delta$, which gives the $\tfrac{3}{128}|X|^3/M$ comparison. It also asserts the §4.1 disjoint-line packing (Sidon including doubles, so $P=U=0$ and no four-sets) for each $p$ and for $p=31,61$, and the constants $c_0<0.484$, $\kappa<5.88$, $\kappa'<5.94$, $\kappa'_{\rm ord}<1.0$. Excerpt:

| p | u | Δ | P | U | avg stray load | max | Lemma 2 bound | Lemma 3 bound |
|---|---|---|---|---|---|---|---|---|
| 17 | arith | 288 | 27744 | 302 | 2404.5 | 3724 | 710.9 | 54.4 |
| 17 | rand $[0,4t)$ | 1135 | 27744 | 2138 | 345.3 | 945 | 79.8 | 13.8 |
| 17 | rand $[0,t^2/2)$ | 41351 | 27744 | 21514 | 9.1 | 34 | 0 | n/a |
| 17 | Sidon | 458425 | 27744 | 27744 | 0 | 0 | 0 | n/a |

The Sidon rows have no strays, but at the cost of $\Delta\approx t^{2.3}$, so $M\ge Q\Delta$ grows beyond $n^2t^2$, as Lemma 3 predicts.
