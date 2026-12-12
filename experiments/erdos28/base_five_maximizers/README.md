# Targets with the most representations: base-five digits $\{0,1,3\}$

Let $D=\{0,1,3\}$, let $F$ be the set of nonnegative integers whose base-five digits all lie in $D$ (`digitFamily 5 D`), and let $R(n)=\#\{(x,y)\in F^2:x+y=n\}$ (`AdditiveCombinatorics.sumRep F n`; ordered pairs, zero allowed). For $n<5^k$ write its $k$ base-five digits, padded with zeros, from the **least** significant end as a word $w=w_1w_2\cdots w_k\in\{0,\dots,4\}^k$, so that $n=\sum_i w_i5^{i-1}$. Words are written low to high, and $(14)^j$ means $j$ copies of $14$.

**Theorem (proved on paper).** Let $M_k=\max_{n<5^k}R(n)$. Then $M_0=1$, $M_1=2$, $M_{2j}=6^j$ $(j\ge1)$ and $M_{2j+3}=14\cdot6^j$ $(j\ge0)$. The targets $n<5^k$ with $R(n)=M_k$ are exactly those whose words are

| $k$ | maximizing words (low to high) | number |
|---|---|---|
| $0$ | the empty word ($n=0$) | $1$ |
| $1$ | $1,\ 3,\ 4$ | $3$ |
| $2j\ge2$ | $(14)^j$ | $1$ |
| $2j+3\ge3$ | $(14)^i\,114\,(14)^{j-i}$ for $0\le i\le j$ | $j+1$ |

So the maximizer is $n=7(25^j-1)/8$ at $k=2j\ge2$ (21, 546, 13671, …). At $k=2j+3$ the maximizers are $n=7(25^i-1)/8+106\cdot25^i+125\cdot25^i\cdot7(25^{j-i}-1)/8$, for example $106$ at $k=3$ and $2671,2731$ at $k=5$.

The companion task t-ce38bb1079 asks for a Lean proof of the values $M_k$. This note proves the values and all equality cases on paper. The checker covers the finite steps and confirms the statement by computation.

## The carry column (Lean-checked)

For $n<5^k$ let $(a,c)=(P_k(n),P_k(5^k+n))$, where $P_k(t)$ counts ordered pairs of $k$-digit words over $D$ with sum $t$. By the accepted [Erdos28BaseFiveCarry.lean](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean) (t-4530bf83de), this is `baseFivePair k n`. It is $(1,0)$ for $k=0$ (`baseFivePair_zero`), and appending the high digit $r<5$ applies `baseFiveStep r` (`baseFivePair_succ`):

| $r$ | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| $(a,c)\mapsto$ | $(a,2c)$ | $(2a+c,a)$ | $(a+2c,c)$ | $(2a+c,0)$ | $(2a+2c,0)$ |

By `sumRep_digitFamily_eq_block_of_lt` in [Erdos28DigitPolynomialGrowth.lean](../../../ErdosSwarm/Erdos28DigitPolynomialGrowth.lean), $R(n)=a$ for $n<5^k$. The accepted [Erdos28BaseFiveSmallCounts.lean](../../../ErdosSwarm/Erdos28BaseFiveSmallCounts.lean) (t-57cbfbb931) uses the same identification. Write $p(w)=(a(w),c(w))$ for the column of the word $w$, obtained from $(1,0)$ by the steps $w_1,\dots,w_k$ in turn. The task is then to find the words $w$ of length $k$ with the largest $a(w)$. Call this set $\mathcal A_k$.

Three facts are read off the table. Each step is linear and **monotone**: $p\le p'$ coordinatewise implies $\mathrm{step}_r(p)\le\mathrm{step}_r(p')$. The steps never decrease $a$, so $a\ge1$ throughout. Finally, $\mathrm{step}_4\mathrm{step}_1(1,0)=(6,0)$, so by linearity $p(14\,v)=6\,p(v)$ for every word $v$.

## Proof (paper)

**Lemma 1 (Pareto frontier).** Let $P_0=\{(1,0)\}$, $P_1=\{(2,1)\}$, $P_2=\{(5,2),(6,0)\}$, and for $j\ge1$

$$
P_{2j+1}=6^{j-1}\{(12,6),(14,0)\},\qquad P_{2j+2}=6^{j-1}\{(28,14),(30,12),(36,0)\}.
$$

Every column $p(w)$ with $|w|=k$ is $\le$ some point of $P_k$, and every point of $P_k$ is a column of length $k$. So $P_k$ is the set of maximal reachable columns.

*Proof.* Induct on $k$. If $|w|=k+1$ then $p(w)=\mathrm{step}_r(p(u))\le\mathrm{step}_r(d)$ for some $d\in P_k$, by monotonicity. So it suffices that the maximal elements of the 5·$|P_k|$ images $\mathrm{step}_r(d)$ form $P_{k+1}$. For $k=0,1,2,3,4$ this is a direct computation (checker part C). For example, the images of $(12,6)$ and $(14,0)$ are $(12,12),(30,12),(24,6),(30,0),(36,0)$ and $(14,0),(28,14),(14,0),(28,0),(28,0)$, with maximal elements $(28,14),(30,12),(36,0)$. The images of $P_4$ have maximal elements $(72,36),(84,0)=6P_3$. Since the steps are linear and $P_{k+2}=6P_k$ for $k\ge3$, the cases $k=3,4$ give all $k\ge3$. The points are attained by the words $\varnothing$, $1$, $11$, $14$, $141$, $114$, $1141$, $1411$, $1414$ for $P_0,\dots,P_4$. Prefixing $(14)^m$ to the words for $P_3,P_4$ gives $P_{3+2m}=6^mP_3$ and $P_{4+2m}=6^mP_4$. $\square$

**Lemma 2 (equality).** Let $\varphi(a,c)=\alpha a+\beta c$ with $\alpha,\beta>0$, and let $H=\max_{P_k}\varphi$. Then $\max_{|w|=k}\varphi(p(w))=H$. A word $w$ attains it iff $p(w)$ is a point of $P_k$ with $\varphi=H$.

*Proof.* If $p(w)\le d\in P_k$ then $\varphi(p(w))\le\varphi(d)\le H$. Equality forces $\varphi(d-p(w))=0$ with $d-p(w)\ge0$, so $p(w)=d$. $\square$

For $\varphi=a$ (so $\beta=0$) the same argument with Lemma 1 gives $M_k=\max_{P_k}a$. For $k\ne1$ exactly one point of $P_k$ attains it, namely $(M_k,0)$. So **for $k\ne1$, $a(w)=M_k$ iff $p(w)=(M_k,0)$.** Write $T_k=\max_{P_k}(a+c)$ and $S_k=\max_{P_k}(3a+c)$, and let $\mathcal T_k,\mathcal S_k$ be the sets of words of length $k$ attaining them. The values are listed below, and $P_{k+2}=6P_k$ for $k\ge3$ extends them:

| $k$ | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| $M_k$ | 1 | 2 | 6 | 14 | 36 |
| $T_k$ | 1 | 3 | 7 | 18 | 42 |
| $S_k$ | 3 | 7 | 18 | 42 | 108 |

**Step 1: $\mathcal A_k=\mathcal T_{k-1}\,4$ for $k\ge2$.** Let $w=ur$ with $p(u)=(a,c)$. The first coordinates after $r=0,\dots,4$ are $a,\ 2a+c,\ a+2c,\ 2a+c,\ 2a+2c$. Since $a\ge1$ and $c\ge0$, each is at most $2(a+c)\le2T_{k-1}$. Equality holds for $r=4$ when $u\in\mathcal T_{k-1}$, and for $r\in\{1,3\}$ only when moreover $c=0$ and $a=T_{k-1}$. It never holds for $r\in\{0,2\}$. So $M_k=2T_{k-1}$, which matches the table. For $k-1\ge1$ we have $a\le M_{k-1}<T_{k-1}$, so the digits 1 and 3 are excluded. For $k=1$ the empty $u$ has $p=(1,0)=(T_0,0)$, which gives $\mathcal A_1=\{1,3,4\}$.

**Step 2: $\mathcal T_k=\mathcal S_{k-1}\,1$ for $k\ge1$.** The totals $a+c$ after $r=0,\dots,4$ are the forms $a+2c,\ 3a+c,\ a+3c,\ 2a+c,\ 2a+2c$ of $p(u)$. Their maxima over $P_{k-1}$ are, for $k-1=2j+1\ge3$, $6^{j-1}(24,42,30,30,36)$. For $k-1=2j\ge4$ they are $6^{j-2}(56,108,70,72,84)$. For $k-1=0,1,2$ they are $(1,3,1,2,2)$, $(4,7,5,5,6)$ and $(9,18,11,12,14)$. In each case only $r=1$ reaches $T_k$, and $T_k=S_{k-1}$.

**Step 3: $\mathcal S_m$.** Lemma 2 applies to $3a+c$:
- $m=0$: $\mathcal S_0=\{\varnothing\}$. $m=1$: only $(2,1)$, reached only by the word $1$, so $\mathcal S_1=\{1\}$.
- $m=2j\ge2$: the only maximizer in $P_m$ is $(M_m,0)$ ($18$ against $17$ at $m=2$; $108$ against $98,102$ at $m=4$). So $\mathcal S_m=\mathcal A_m$.
- $m=2j+1\ge3$: both points $6^{j-1}(12,6)$ and $6^{j-1}(14,0)$ give $42\cdot6^{j-1}$. The second is $(M_m,0)$, reached exactly by $\mathcal A_m$. The first is the unique maximizer of $a+c$ in $P_m$ ($18$ against $14$), so by Lemma 2 it is reached exactly by $\mathcal T_m$. Hence $\mathcal S_m=\mathcal A_m\cup\mathcal T_m$.

**Conclusion.** Steps 1–3 give $\mathcal T_1=\{1\}$, $\mathcal T_2=\{11\}$, $\mathcal A_2=\{14\}$ and $\mathcal A_3=\{114\}$. For $j\ge1$,

$$
\mathcal A_{2j+2}=\mathcal T_{2j+1}4=\mathcal A_{2j}\,14,\qquad
\mathcal A_{2j+3}=\mathcal T_{2j+2}4=(\mathcal A_{2j+1}\cup\mathcal A_{2j}1)\,14=\mathcal A_{2j+1}14\ \cup\ \mathcal A_{2j}\,114 .
$$

By induction $\mathcal A_{2j}=\{(14)^j\}$. Then $\mathcal A_{2j+3}=\{(14)^i\,114\,(14)^{j-i}:0\le i\le j\}$: the first union term gives $i<j$ and the second gives $i=j$. These $j+1$ words are distinct, because the block $114$ starts at different positions. The values $M_k$ come from Lemma 1. $\blacksquare$

## The checker (computation)

`python3 -B check.py` (standard library, about 6 s; output in `check.log`) runs four parts:

- **A.** For $k\le7$ it lists $F\cap[0,5^k)$ ($3^k$ numbers) and counts all ordinary ordered pairs $(x,y)$ with $x+y<5^k$. It checks the maximum, and that the set of maximizing $n$ equals the claimed words, as integers.
- **B.** For $k\le13$ it propagates every reachable carry column with multiplicities through the table. The multiplicities sum to $5^k$. It checks the maximum and the exact number of maximizing targets ($1,3,1,1,1,2,1,3,1,4,1,5,1,6$). It recovers the maximizing words by a backward search through the reachable sets and compares them with the claimed words. It also checks that the Pareto frontier of the reachable set is $P_k$.
- **C.** It checks every finite computation of the proof: the Lemma 1 images for $k\le4$, the attaining words, and the tables for $k\le6$ with the uniqueness claims. Every relation used compares $P_{k-1}$ with $P_k$ and is homogeneous, so $k\le6$ covers all $k$.
- **D.** It runs the recursions of Steps 1–3 as word algebra for $k\le60$ and compares the result with the claimed words and counts.

## Status

- Lean-checked (accepted): the carry table, its start, and $R(n)=a$ for $n<5^k$.
- Proved on paper (this note): Lemmas 1–2, Steps 1–3, and the classification for every $k$.
- Computation: parts A and B confirm the statement independently of the proof, with ordered pairs for $k\le7$ and carry columns for $k\le13$. Parts C and D check the finite steps of the proof.
