# The three-type system (04)|2|6: exact conditions, what saturation forces, and where it stops

Task t-a87e5df042, a step toward t-6e4b61e654 (the decision for the 34 block partitions at $3/4$).
**This note decides neither the three-type constant nor any of the 34 partitions.** It records a
small system showing the same gap between pair counting and the known constructions, proposed as
a calibration by cc-slate-heron (entry 11921 §2, thread of t-6e4b61e654; not in the repository): three
types $(04)$, $2$, $6$ of the eight-block host. What is established: admissibility is equivalent to
four explicit conditions (Lemma 1); the total is at most $(\sqrt3+o(1))\sqrt L$ and the known
constructions reach $\sqrt2\,\sqrt L$ (§1); in the cyclic model, an exact tiling by the shift-2
differences forces $\widehat{1_A}$ to vanish somewhere (Proposition 2, with a version for systems
near the budget, Proposition 3); the fourth-order counts fixed by Lemma 1 are consistent with
saturation (§4, an exact rational point); small searches are uninformative (§5), except that no
$(5,5,5)$ system exists in $\mathbb Z_{75}$, so the balanced family of §5 stops at $k=4$
([exhaustive enumeration](ADMISSIBLE_555.md)).

No balanced system with (i) and the exact tiling exists in $\mathbb Z_{3k^2}$ for **any $k\ge2$**.
Theorem E and Corollary E′ (§3a, t-b0b14edd81) first proved this outside 2,526 sizes using
the number of spectral zeros. A paper proof for all sizes uses the character orders and the
value at zero of the difference count in Proposition 2. Whether admissible systems can cover
$N-o(N)$ residues as $k\to\infty$ remains open.
[Balanced exact tiling theorem](EXACT_CYCLIC.md)

| Claim | Status |
|---|---|
| Lemma 0: $m$ Sidon sets in $[0,L)$ with pairwise disjoint difference sets have total size $\le\sqrt{mL}+O(mL^{1/4})$ | proved on paper (§1) |
| Upper baseline: $\lvert A\rvert+\lvert X\rvert+\lvert Y\rvert\le(\sqrt3+o(1))\sqrt L$ | proved on paper (Lemma 0 and Lemma 1 (i)) |
| The profile $(1,1,1)/\sqrt3$ passes every single-shift budget ($3,3,2,1$ at $s=0,2,4,6$) and the joint packing test | computation, exact (`baselines.py`, using the accepted `gap_matrix`); observed in entry 11921 |
| Lower baseline: constructions with total $(\sqrt2-o(1))\sqrt L$ | proved on paper (§1); five instances checked against the definition (`baselines.py`) |
| Slice systems with $X$, $Y$ in one slice (the "group-type" class as defined in §1) have total $\le(\sqrt2+o(1))\sqrt L$ | proved on paper for the class defined in §1; the observation is credited to entry 11921, whose wording I restate, not quote |
| Lemma 1 (admissible $\iff$ (i)–(iv)) and the list of free coincidences | proved on paper; (i)–(iv) checked against the definition on all 299,592 systems with $L\le6$ and on 60,000 random systems, 0 mismatches (`verify_conditions.py`) |
| Proposition 2 (exact tiling $\Rightarrow$ identity (1) $\Rightarrow$ zeros of $\widehat{1_A}$, bound (2)) | proved on paper, for a finite abelian group; confirmed on all 96 and 25,596 tilings (T) with $0\in A$, $|A|=|X|=|Y|=k$, of $\mathbb Z_{12}$ and $\mathbb Z_{27}$, of which 32 and 108 have $A$ Sidon (`tiling_bruteforce.py`, floating point); says nothing directly about integer systems (§3, caveat) |
| Proposition 3 (inequalities (3), (4), (5) for systems in a finite abelian group) | proved on paper; evaluated on four examples (`check_examples.py`, floating point for the Fourier sides) |
| Lemma Z: a Sidon set of size $k$ in an abelian group of order $N$ has $\hat a(\chi)\ne0$ when $k\varphi(n)\ge N2^{\omega(n)-1}$, $n$ the order of $\chi$; fewer than $\tau(N)2^{\omega(N)-1}N/k$ zeros in $\mathbb Z_N$ | proved on paper (§3a); checked on 2,275 random maximal Sidon sets, $N\le120$ (`sidon_zeros.py`, floating point) |
| Theorem E: no $(A,X,Y)$ with $\lvert A\rvert=\lvert X\rvert=\lvert Y\rvert=k$, (i) and the exact tiling (T) in $\mathbb Z_{3k^2}$, for every prime $k\ge97$, and for every $k\ge100$ with $48\,\tau(9k^4)\le k$, in particular every $k\ge131{,}606{,}784$ | proved on paper (§3a), from Proposition 2 and Lemma Z; exact case and cyclic groups only |
| The same for every $k\ge2$ outside a list $U$ of 2,526 values (`undecided_k.txt`), $\max U=380{,}380$; so for every $k>380{,}380$ | paper proof (criterion (6), Corollary E′, completeness of the enumeration) together with an exact integer computation: the 60,308 values with $48\,\tau(9k^4)>k$ enumerated and (6) evaluated on each (`tiling_threshold.py`) |
| No balanced system with (i) and (T) in $\mathbb Z_{3k^2}$ for every $k\ge2$, including all of $U$ | [Paper proof for all sizes](EXACT_CYCLIC.md) and [independent exact checks](exact_cyclic.py) |
| No balanced system with (i) and (T) in any abelian group of order $3p^2$ for every prime $p$ | [Paper proof, including both small primes](PRIME_TILINGS.md) and [exact checks](prime_tilings.py) |
| No system with (i) and (T) in $\mathbb Z_N$, $6\le N\le26$ (three size triples skipped) | computation, exact enumeration (`tilings_i.py`) |
| At most $\tfrac25(1+o(1))$ of the characters are zeros of $\widehat{1_A}$, $A$ Sidon of size $\sqrt{N/3}$ | proved on paper (§4), for any abelian group; in $\mathbb Z_N$ superseded by Lemma Z |
| Small Fourier coefficients along a sequence approaching the group bound $\sqrt3$ | [The finite inequalities and their limit](SMALL_SPECTRUM.md) give a fraction at least $(\sqrt5-1)/6$ at shrinking normalized cutoffs, also for overlapping $X,Y$ and asymptotically equal sizes. |
| The degree-four moment conditions of §4 are jointly satisfiable | Exact rational witness with mass $13/63$ at $\alpha=0$ (`moment_point.json`, `verify_moment_point.py`). |
| Full attainable range of the mass on $\{\alpha=0\}$ in the degree-four relaxation | $[(\sqrt5-1)/6,2/5]$ by [two explicit endpoint measures](SMALL_SPECTRUM.md#both-endpoints-are-attained-in-the-moment-problem), checked over $\mathbb Q(\sqrt5)$. |
| Balanced $(k,k,k)$ in $\mathbb Z_{3k^2}$ exist for $k=2,3,4$ | computation, exact (witnesses rechecked by `check_examples.py`: (i)–(iv) modulo $N$, and the definition over the integers) |
| No exact tiling (T) with (i)–(iv) in $\mathbb Z_{3k^2}$ for $k=2,3$ | computation, exact, two independent ways (`sat3.py` with cadical; `tiling_bruteforce.py`) |
| Maximum shift-2 coverage for admissible $(k,k,k)$ at $N=3k^2$, $k=2,3,4$ | 11 of 12, 24 of 27 and 41 of 48 residues by [exact enumeration](NEAR_TILING.md). At $k=4$ every system has one common point of $X,Y$. |
| Noncyclic abelian groups of orders 12, 27 and 48 | Only $C_2\times C_6$ and $C_3\times C_9$ admit balanced triples, with 576 and 103,518 labelled triples and maximum coverages 9 and 24. [Classification, witnesses and two paper exclusions](ABELIAN_SMALL.md) |
| No $(5,5,5)$ with (i)–(iv) in $\mathbb Z_N$, permitted coincidences allowed, at $N=67,71,75,79$; so no balanced system in $\mathbb Z_{3k^2}$ at $k=5$ | computation, exact: two independent exhaustive enumerations at $N=75$, one at $67,71,79$; both reproduce the accepted $k=2,3,4$ tables (t-e264bde10d, [ADMISSIBLE_555.md](ADMISSIBLE_555.md)); cyclic model only |
| Largest common size of three admissible sets in each abelian group of order 75 | Four. Two exhaustive searches exclude five in the noncyclic group as well, and direct witnesses attain four in both groups. [Order-75 classification](ORDER_75.md) |
| No balanced system with (i) and (T) in an abelian group of order $3k^2$ whose largest cyclic factors satisfy criterion (5); in particular at $k=p^a$, $p\ge5$, whenever the $p$-component has exponent above $p^a$ | [Paper proof](DIRECT_FACTOR.md), exact case only; explicit-character checks in all 42 groups with $k\le10$. Coverage table for $k\le30$ (214 groups): 29 cyclic, 45 noncyclic by (5), 8 by the enumerations ($k\le5$), 7 by the prime-size theorem ($C_p\times C_{3p}$, $7\le p\le29$), 20 by the 2-torsion test $|G[2]|\le k$ (Lemma 4, proved on paper; checked on all tilings (T) with $k=2$), 105 open (`direct_factor.py`) |
| $\limsup_L\max(\lvert A\rvert+\lvert X\rvert+\lvert Y\rvert)/\sqrt L\in[\sqrt2,\sqrt3]$: its value | **open** |
| The 34 partitions and t-6e4b61e654 | **open**, not addressed |

No Lean is involved. The only literature used is the offline reference cited in §1.

## 0. Setting

$M=8L$, $L\ge1$. *Column sets* are $A,X,Y\subseteq\{0,\dots,L-1\}$. They define fibres of three types:
$\{a,\ a+4L\}$ for $a\in A$ (type $(04)$, two options), $\{x+2L\}$ for $x\in X$ (type $2$) and
$\{y+6L\}$ for $y\in Y$ (type $6$). A *transversal* chooses one option from each fibre. The system
$(A,X,Y)$ is *admissible* if every transversal is an integer Sidon set, repeated summands allowed:
$p+q=p'+q'$ forces $\{p,q\}=\{p',q'\}$ as multisets. This is the setting of
[upper-block-34 §1](../NOTES.md) and [four-column §0](../four-column/NOTES.md) for the family of
types $(04),2,6$ (the blocks $1,3,5,7$ are unused). The same column may occur in different types;
the fibres are then still disjoint, since their blocks differ.

For a subset $S$ of an abelian group, $D_S=(S-S)\setminus\{0\}$, and $S$ is *Sidon* if $s_1+s_2=s_3+s_4$
forces $\{s_1,s_2\}=\{s_3,s_4\}$; equivalently every element of $D_S$ is $s-s'$ for exactly one ordered
pair. The *three-type constant* is $\limsup_{L\to\infty}\max(|A|+|X|+|Y|)/\sqrt L$ over admissible
systems.

## 1. The two baselines

**Lemma 0.** Let $S_1,\dots,S_m\subseteq\{0,\dots,L-1\}$ be Sidon sets whose difference sets $D_{S_i}$ are
pairwise disjoint, and $n=\sum_i|S_i|$. Then for every integer $u\ge1$
$$n^2\le m\,(L+u)\Bigl(1+\frac nu\Bigr),\qquad\text{hence}\qquad n\le\sqrt{mL}+O\bigl(mL^{1/4}\bigr).$$

**Proof.** For $z=-u+1,\dots,L-1$ let $a_i(z)=|S_i\cap[z,z+u)|$. Each element lies in $u$ windows, so
$\sum_z\sum_ia_i(z)=un$. An ordered pair $s\ne s'$ of $S_i$ lies in $(u-|s-s'|)_+$ windows, and each
nonzero $d$ is the difference of at most one ordered pair in at most one $S_i$. Hence
$\sum_z\sum_ia_i(z)(a_i(z)-1)\le\sum_{d\ne0}(u-|d|)_+=u(u-1)$ and $\sum_z\sum_ia_i(z)^2\le u(u-1)+un$.
There are $m(L+u-1)$ pairs $(z,i)$, so Cauchy–Schwarz gives $u^2n^2\le m(L+u-1)\,u\,(u-1+n)$, which is
the first claim. With $u=\lceil L^{3/4}\rceil$ and $b=m(L+u)/u\le m(L^{1/4}+1)$ the inequality
$n^2\le bn+m(L+u)$ gives $n\le b+\sqrt{m(L+u)}\le b+\sqrt{mL}+\tfrac12\sqrt m\,u/\sqrt L$ (using
$\sqrt{c+d}\le\sqrt c+d/(2\sqrt c)$), and $u/\sqrt L\le2L^{1/4}$. ∎

**Upper baseline, $\sqrt3$ (proved).** By Lemma 1 (i) below, $A,X,Y$ satisfy Lemma 0 with $m=3$:
$|A|+|X|+|Y|\le\sqrt{3L}+O(L^{1/4})$. This uses shift 0 only.

**The relaxation allows $\sqrt3$ (computation; observed in entry 11921 §2).** In the constant-profile
relaxation of [upper-block-34 §2](../NOTES.md), with $(|A|,|X|,|Y|)\approx(\alpha,\xi,\eta)\sqrt L$,
the single-shift conditions are
$$\alpha^2+\xi^2+\eta^2\le1\ (s=0),\qquad 2\alpha\xi+\alpha\eta\le1\ (s=2),\qquad
\alpha^2+\xi\eta\le1\ (s=4),\qquad\alpha\eta\le1\ (s=6).$$
`baselines.py` obtains these forms from the accepted `gap_matrix` of
[blocks.py](../../upper-fibre-dichotomy/blocks.py): for $v=(1,1,1)$ the budgets are $3,3,2,1$ at
$s=0,2,4,6$ and $0$ at odd $s$. So $(1,1,1)/\sqrt3$ satisfies all of them, with shifts 0 and 2 tight,
and the maximum of $\alpha+\xi+\eta$ is $\sqrt3$ by the first condition. The profile also passes the
joint packing test of upper-block-34 Proposition 2: the nine ordered type pairs split into three
packings of pairwise disjoint shift sets, $\{AA,AX\}$, $\{XX,XA,XY,YX\}$, $\{YY,AY,YA\}$ (checked by
the script). So neither test of the parent note separates this system from $\sqrt3$.

**Lower baseline, $\sqrt2$ (proved).** Let $p\equiv3\pmod4$ be prime, $m=p(p-1)/2$ (odd), $g$ a
primitive root modulo $p$, and $S\subseteq\mathbb Z_{2m}=\mathbb Z_{p(p-1)}$ Ruzsa's set
$\{s_i:\ s_i\equiv i\ (\mathrm{mod}\ p-1),\ s_i\equiv g^i\ (\mathrm{mod}\ p),\ 1\le i\le p-1\}$, of size $p-1$.
It is Sidon: $s_i+s_j=s_k+s_l$ gives $i+j\equiv k+l$ modulo $p-1$, so $g^ig^j=g^kg^l$, and
$g^i+g^j=g^k+g^l$ modulo $p$; the pairs $\{g^i,g^j\}$, $\{g^k,g^l\}$ are then the roots of one quadratic
over $\mathbb F_p$, so $\{i,j\}=\{k,l\}$. (This is Ruzsa's construction. The same graph and the same
quadratic argument are in the swarm's offline reference collection, `reference/park-erdos-530/paper/main.tex`, lines 135–147 (not in this repository),
which cites I. Z. Ruzsa, *Solving a linear equation in a set of integers I*, Acta Arith. 65 (1993),
259–282, Theorem 4.4. I did not consult Ruzsa's paper itself.) Under
$\mathbb Z_{2m}\cong\mathbb Z_m\times\mathbb Z_2$ let $S_0,S_1\subseteq\mathbb Z_m$ be the two slices,
read as integers in $[0,m)$, and $L=m$. Two systems are admissible:

- $A=S_0$ and $X\sqcup Y=S_1$ (any splitting). Each failure of (i)–(iv) is an equation
  $c_1+c_2=c_3+c_4$ between columns which holds modulo $m$ and whose slice labels balance
  ((i): the same two labels on both sides, for instance $a+x'=a'+x$ for $D_A\cap D_X$; (ii): $x+a'=y+a$,
  labels $1+0=1+0$; (iii), (iv): $x+x'=a+a'$ and $x+y=a+a'$, labels $1+1=0+0$ in $\mathbb Z_2$), so it
  is a coincidence in $S$ and must be trivial there; the trivial ones are exactly those permitted,
  and for (iii), (iv) there is none because the labels of the two sides differ.
- $A=\emptyset$, $X=S_0$, $Y=S_1$: only (i) is in force, and it holds for the same reason.

Both have total $p-1=(\sqrt2-o(1))\sqrt L$. For general $L$ take the largest such $p$ with
$p(p-1)/2\le L$; by the prime number theorem for arithmetic progressions $p=(1-o(1))\sqrt{2L}$. `baselines.py` builds
the sets for $p=7,11,19,23,31$ and checks both systems against the definition.

**Slice constructions stop at $\sqrt2$ (proved for the class defined here).** Entry 11921 §2, as
summarized in the statement of this task, says that constructions of group type (one Sidon set in
an abelian group, one translate per type) give at most $\sqrt2$. I make the class precise as
follows; the definition and its wording are mine, and the claim below is proved only for it. A *slice system* is
an abelian group $\Gamma$, a Sidon set $S\subseteq\mathbb Z\times\Gamma$, labels
$\gamma_A,\gamma_X,\gamma_Y$, and column sets $A\subseteq S_{\gamma_A}$, $X\subseteq S_{\gamma_X}$,
$Y\subseteq S_{\gamma_Y}$ inside $[0,L)$, where $S_\gamma=\{c:(c,\gamma)\in S\}$. The Sidon property
of $S$ excludes a column equation $c_1+c_2=c_3+c_4$ only when the labels balance. For (ii),
$x+a'=y+a$, they balance if and only if $\gamma_X=\gamma_Y$. Call the slice system *group-type* if
$\gamma_X=\gamma_Y$ and it satisfies (i).

*Claim.* A group-type slice system has $|A|+|X|+|Y|\le\sqrt{2L}+O(L^{1/4})$.

*Proof.* $W=X\cup Y$ lies in one slice, so it is a Sidon set, and $|X\cap Y|\le1$ by (i). If
$\gamma_A=\gamma_X$, all three sets lie in one Sidon set of $[0,L)$ and meet pairwise in at most one
point, so the total is at most $\sqrt L+O(L^{1/4})$. Otherwise $a-a'=w-w'$ with $a\ne a'$ would be the
coincidence $(a,\gamma_A)+(w',\gamma_X)=(a',\gamma_A)+(w,\gamma_X)$ in $S$, nontrivial because the
labels differ; so $D_A\cap D_W=\emptyset$ and Lemma 0 with $m=2$ applies to $A,W$. ∎

The claim concerns this method of proving admissibility, not admissible systems in general: the
second construction above has $\gamma_X\ne\gamma_Y$ and is admissible because $A=\emptyset$ makes (ii)
vacuous. The only fact used is that $X\cup Y$ is Sidon. So any admissible system with total above
$\sqrt{2L}+O(L^{1/4})$ has $X\cup Y$ not Sidon: it uses one of the free families $XX{=}YY$,
$XX{=}XY$, $YY{=}XY$ of §2.

## 2. Exact conditions

**Lemma 1.** $(A,X,Y)$ is admissible if and only if

- (i) $A$, $X$, $Y$ are Sidon sets and $D_A$, $D_X$, $D_Y$ are pairwise disjoint;
- (ii) $x-y=a-a'$ with $x\in X$, $y\in Y$, $a,a'\in A$ forces $a=a'$ (and then $x=y$);
- (iii) $x+x'=a+a'$ with $x,x'\in X$, $a,a'\in A$ forces $a=a'$ (the case $x=x'$ included);
- (iv) $x+y\ne a+a'$ for all $x\in X$, $y\in Y$, $a,a'\in A$, the case $a=a'$ included.

**Proof.** Call an ordered pair $(p,p')$ of distinct options a *record* and $p-p'$ its *value*. A
transversal $T$ fails to be Sidon exactly when it contains two different records $(p,p')\ne(q',q)$
with equal values, $p-p'=q'-q$. (If $p+q=p'+q'$ with $\{p,q\}\ne\{p',q'\}$ then $p\ne p'$, $q'\ne q$
and $(p,p')\ne(q',q)$; conversely two such records give $p+q=p'+q'$, and $\{p,q\}=\{p',q'\}$ with
$p\ne p'$ would mean $p=q'$, $q=p'$, the same record. Repeated summands are the cases $p=q$, that is
$2p=p'+q'$, and $p'=q'$, that is $p+q=2p'$; the two records then share an option.) An option is
$c+bL$ with a column $c\in[0,L)$ and $b\in\{0,2,4,6\}$, so the value of a record is its column
difference plus $L$ times its block shift $b-b'$, and two records have equal values if and only if
their shifts are equal and their column differences are equal (two column differences differ by
less than $2L$ in absolute value, and the shifts are even). The options of two records (four, or
three if they share one) lie in a common transversal if and only if no fibre contributes two
different options, that is, no $a\in A$ occurs in block 0 and in block 4. So the system is admissible
if and only if there is no *violation*: two different records with equal shift and equal column
difference whose options contain no column of $A$ in both blocks. Below, a record is written by its
column difference, and "equal" records are records of equal value.

*Shift 0*: records $a-a'$ in block 0, $a-a'$ in block 4, $x-x'$, $y-y'$, all nonzero. Choosing every
$a$ in block 0 shows that (i) is necessary. Assume (i). Two equal records have the same type and
the same ordered pair of columns; for $X$ and $Y$ they are then the same record, and for $A$ they are
the same record or use the same columns in different blocks, which is not a violation.

*Shift 4*: records $a-a'$ ($a$ in block 4, $a'$ in block 0, $a\ne a'$ since they are chosen together)
and $y-x$. Two of the first kind are equal only as the same record, by (i). Two of the second kind:
$y-x=y'-x'$ gives $y-y'=x-x'$, so both are 0 by (i). One of each: $a-a'=y-x$ with $a\ne a'$ involves
four distinct fibres and is a violation; its absence is (ii).

*Shift 2*: records $x-a$ ($a$ in block 0), $a-x$ ($a$ in block 4), $y-a$ ($a$ in block 4). Two
records of one kind are equal only as the same record, by (i) ($x-a=x'-a'$ gives $x-x'=a-a'$).
First against second: $x-a=a'-x'$ has $a$ in block 0 and $a'$ in block 4, a violation unless $a=a'$:
this is (iii). First against third: $x-a=y-a'$, again $a$ in block 0 and $a'$ in block 4, a violation
unless $a=a'$: this is (ii). Second against third: $a-x=y-a'$ with $a$, $a'$ both in block 4, always
a violation, also for $a=a'$: this is (iv).

*Shift 6*: records $y-a$ only, equal only as the same record by (i). Negative shifts give the same
equations, and no other shift occurs. ∎

**What stays free.** Every condition is about an equation $c_1+c_2=c_3+c_4$ between two unordered
pairs of typed columns. There are 21 families (6 pair types, taken two at a time with repetition):

| Family (pair of types $=$ pair of types) | Status |
|---|---|
| $AA{=}AA$, $XX{=}XX$, $YY{=}YY$, $AX{=}AX$, $AY{=}AY$, $XY{=}XY$ | only trivial solutions, by (i) |
| $AX{=}AY$ ($a+x=a'+y$) | only $a=a'$, $x=y$, by (ii) |
| $AA{=}XX$ ($a+a'=x+x'$) | only $a=a'$, by (iii); $x+x'=2a$ is permitted |
| $AA{=}XY$ ($a+a'=x+y$) | no solution, by (iv) |
| $AA{=}YY$, $XX{=}YY$ | free |
| $AA{=}AX$, $AA{=}AY$ ($D_A$ against $X-A$, $Y-A$) | free |
| $XX{=}AX$, $XX{=}XY$, $XX{=}AY$ ($D_X$ against $A-X$, $Y-X$; $X-A$ against $Y-X$) | free |
| $YY{=}AY$, $YY{=}XY$, $YY{=}AX$ ($D_Y$ against $A-Y$, $X-Y$; $Y-A$ against $X-Y$) | free |
| $AX{=}XY$, $AY{=}XY$ ($D_X$ against $A-Y$; $D_Y$ against $A-X$) | free |

The 12 free families are unconstrained by admissibility: the definition imposes nothing beyond
(i)–(iv).

**Equal columns in different types** are allowed and treated as different fibres. The conditions
imply: $|A\cap X|,|A\cap Y|,|X\cap Y|\le1$ (two common columns $c\ne c'$ give $c-c'$ in two difference
sets, against (i)); $A\cap X$ and $A\cap Y$ are not both nonempty ($x\in A\cap X$, $y\in A\cap Y$ give
$x+y\in A+A$, against (iv)). A column in $A\cap X$ is the permitted case $x=x'=a$ of (iii). For $L=1$
the only inadmissible system is $A=X=Y=\{0\}$.

`verify_conditions.py` compares (i)–(iv) with the definition (two pairs of options with equal sums,
different as multisets, no fibre used with two options) on every triple of subsets of $[0,L)$ for
$L\le6$ (299,592 systems, 8,986 admissible) and on 60,000 random systems with $3\le L\le14$ (seed 1):
0 mismatches.

**Exceptions to pair counting.** The coincidences permitted by (ii), (iii) number $O(\sqrt L)$: one
common column of $X$ and $Y$, and for each $a$ at most two ordered pairs $(x,x')$ with $x+x'=2a$.

## 3. What saturation forces, in the cyclic model

**Model and caveat.** In this section the columns lie in a finite abelian group $G$ of order $N$, and
(i)–(iv) are read in $G$. The relation to the integer systems of §0 is as follows.

- If (i)–(iv) hold in $\mathbb Z_N$, then they hold for the representatives in $[0,N)$, because an
  integer equation implies the congruence. So a system in $\mathbb Z_N$ is an admissible integer
  system with $L=N$ and the same sizes: constructions transfer, with the same ratio to $\sqrt N$.
- The converse fails: an integer system need not satisfy (i)–(iv) modulo $L$. It does satisfy them
  modulo any $N\ge2L-1$, which loses a factor $\sqrt2$ in the ratio.
- Hence **upper bounds do not transfer**: a bound $c\sqrt N$ for systems in $\mathbb Z_N$ gives only
  $c\sqrt{2L}$ for integer systems. Propositions 2 and 3 are statements about the model. In the
  integers the shift-2 budget is a window count (upper-block-34 Theorem 1), there is no tiling of a
  group, and no analogue of (1) is proved here. Pair counting gives the same constant $\sqrt3$ in the
  model ($|D_A|+|D_X|+|D_Y|\le N-1$), which is why the model is used as a calibration.

Put $W=X\cup Y$. For $f:G\to\mathbb C$ and a character $\chi$ let $\hat f(\chi)=\sum_gf(g)\chi(g)$;
write $\hat a,\hat x,\hat y,\hat w$ for the transforms of $1_A,1_X,1_Y,1_W$, and
$r_{S-S}(g)=\#\{(s,s')\in S^2:s-s'=g\}$, whose transform is $|\hat s|^2$. The shift-2 budget is met
exactly, with none of the permitted exceptions, when the $|A|(2|X|+|Y|)$ differences $x-a$, $y-a$,
$a-x$ are distinct and fill $G$:
$$G=(W-A)\ \sqcup\ (A-X),\qquad X\cap Y=\emptyset,\qquad N=|A|\,(|W|+|X|). \tag{T}$$

**Proposition 2 (exact case).** Assume (T), $|A|\ge2$ and $Y\ne\emptyset$; (i)–(iv) are not needed.
Then for every nontrivial character $\chi$
$$\hat w(\chi)\overline{\hat a(\chi)}+\hat a(\chi)\overline{\hat x(\chi)}=0,\qquad
 |\hat a(\chi)|^2\bigl(|\hat w(\chi)|^2-|\hat x(\chi)|^2\bigr)=0. \tag{1}$$
Consequently, with $f=r_{W-W}-r_{X-X}$ and $c=|Y|/|A|$,
$$\sum_{\chi\ne1,\ \hat a(\chi)=0}\bigl(|\hat w(\chi)|^2-|\hat x(\chi)|^2\bigr)^2
 =N\sum_{g\in G}(f(g)-c)^2\ \ge\ N\,\bigl(|Y|-c\bigr)^2>0, \tag{2}$$
so $\hat a$ vanishes at some nontrivial character. Moreover $Y-A=A-Y$, so $\hat y\,\overline{\hat a}$
is real.

**Proof.** (T) says $1_W*1_{-A}+1_A*1_{-X}=1_G$. The transform of $1_S*1_{-T}$ is
$\hat s\,\overline{\hat t}$, and that of $1_G$ vanishes at $\chi\ne1$: this is the first identity of
(1). It gives $|\hat w||\hat a|=|\hat a||\hat x|$, hence the second. The transform of $f$ is
$|\hat w|^2-|\hat x|^2$; by (1) it vanishes at every $\chi\ne1$ with $\hat a(\chi)\ne0$, and at
$\chi=1$ it equals $|W|^2-|X|^2=|Y|(|W|+|X|)=cN$. So the transform of $f-c$ is supported on
$\{\chi\ne1:\hat a(\chi)=0\}$ and agrees with that of $f$ there; Parseval gives the equality in (2).
The inequality keeps the term $g=0$, where $f(0)=|W|-|X|=|Y|$; and $|Y|\ne|Y|/|A|$. Finally (T) reads
$G=(X-A)\sqcup(Y-A)\sqcup(A-X)$; applying $g\mapsto-g$, $G=(A-X)\sqcup(A-Y)\sqcup(X-A)$; so
$Y-A=G\setminus\bigl((X-A)\sqcup(A-X)\bigr)=A-Y$. ∎

So a system meeting the shift-2 budget exactly cannot have a flat spectrum on $A$ (for a perfect
difference set $|\hat a|^2$ is constant off the trivial character).

**Shift 0 tight as well.** Assume (i), (ii) and $X\cap Y=\emptyset$. Then $D_A$ is disjoint from
$W-W$ ($D_X$, $D_Y$ by (i); $\pm(X-Y)$ by (ii)), so $X-Y\subseteq G\setminus(\{0\}\cup D_A)$ and
$$\bigl|(X-Y)\setminus(D_X\cup D_Y)\bigr|\ \le\ N-1-|D_A|-|D_X|-|D_Y| .$$
If shift 0 is exactly tight, $D_A\sqcup D_X\sqcup D_Y=G\setminus\{0\}$, this is
$X-Y\subseteq D_X\cup D_Y$: every difference between $X$ and $Y$ repeats inside $X$ or inside $Y$.
(In the balanced case $|A|=|X|=|Y|=k$ the two exact conditions cannot hold together, since
$3k^2\ne3k(k-1)+1$; the inequality is the usable form.)

**Proposition 3 (near the budget).** Let $(A,X,Y)$ satisfy (i)–(iv) in $G$ with $X\cap Y=\emptyset$,
and $P=|A|(|W|+|X|)$, the number of shift-2 differences. With $f$ as above and
$c=(|W|^2-|X|^2)/N$,
$$\sum_{\chi\ne1}|\hat a|^2\,\bigl|\,|\hat w|^2-|\hat x|^2\bigr|\ \le\
 N\sqrt{N-P+4|A|}\;\Bigl(\sqrt{|A||W|}+\sqrt{|A||X|}\Bigr), \tag{3}$$
$$\sum_{\chi\ne1}\bigl(|\hat w|^2-|\hat x|^2\bigr)^2=N\sum_g(f(g)-c)^2\ \ge\
 N\Bigl((|Y|-c)^2+|D_A|\,c^2\Bigr). \tag{4}$$

**Proof.** Let $r=1_W*1_{-A}+1_A*1_{-X}$ and $e=1_G-r$. Among the $P$ differences, $w-a=w'-a'$
forces $a=a'$, $w=w'$ (by (i), and by (ii) with $X\cap Y=\emptyset$), and $a-x=a'-x'$ is trivial by
(i). A coincidence $w-a=a'-x'$ is $w+x'=a+a'$: impossible for $w\in Y$ by (iv), and for $w\in X$ it
forces $a=a'$ by (iii), that is $x+x'=2a$. Since $X$ is Sidon, for each $a$ at most two ordered pairs
$(x,x')$ have $x+x'=2a$. So $r\le2$, at most $2|A|$ elements have $r=2$, and from
$\sum_gr(g)=P$, $\sum_ge(g)^2=\#\{r=0\}+\#\{r=2\}=N-P+2\,\#\{r=2\}\le N-P+4|A|$. For $\chi\ne1$ put
$p=\hat w\overline{\hat a}$, $q=-\hat a\overline{\hat x}$; then $p-q=\hat r=-\hat e$ and
$\bigl||p|^2-|q|^2\bigr|\le|\hat e|\,(|p|+|q|)$. Sum over $\chi\ne1$, apply Cauchy–Schwarz and the
triangle inequality in $\ell^2$, and use Parseval three times: $\sum_\chi|\hat e|^2=N\sum_ge^2$;
$\sum_\chi|p|^2=N\,\#\{w-a=w'-a'\}=N|A||W|$; $\sum_\chi|q|^2=N|A||X|$. This is (3). The equality in
(4) is Parseval for $f-c$, whose transform vanishes at $\chi=1$. For the inequality, $f(0)=|Y|$ and
$f=0$ on $D_A$, which meets neither $W-W$ nor $X-X$. ∎

**Corollary (what (3) and (4) give together).** For $\delta,T>0$ let $B$ be the set of $\chi\ne1$
with $|\hat a|^2\ge\delta|A|$ and $\bigl||\hat w|^2-|\hat x|^2\bigr|\le T|A|$. Then
$$\sum_{\chi\in B}\bigl(|\hat w|^2-|\hat x|^2\bigr)^2\le\frac T\delta\cdot\text{(right side of (3))}.\tag{5}$$
(On $B$, $F^2\le T|A|\,|F|\le (T/\delta)\,|\hat a|^2|F|$ with $F=|\hat w|^2-|\hat x|^2$; sum and use (3).) In the
balanced regime $|A|=|X|=|Y|=k$, $N-P=\eta N$ with $\eta$ fixed, the right side of (3) is at most
$(1+\sqrt2)\sqrt{\eta/3}\,N^2(1+o(1))$ and the right side of (4) is
$\tfrac13(1-\eta)\bigl(1+(1-\eta)^2\bigr)N^2(1+o(1))$. So when $\eta$ is small, all but a fraction
$O(\sqrt\eta\,T/\delta)$ of the $\ell^2$ mass of $|\hat w|^2-|\hat x|^2$ lies where
$|\hat a|^2<\delta k$ or where $\bigl||\hat w|^2-|\hat x|^2\bigr|>Tk$. The shift-zero discrepancy controls
the contribution from the second set
in the near-saturating regime. [Untruncated bound and explicit small-coefficient density](SMALL_SPECTRUM.md#finite-estimates)
`check_examples.py` evaluates both sides of (3)
and (4) on four examples.

## 3a. Exact tilings do not exist for large $k$ (cyclic model)

*Added by the follow-up task t-b0b14edd81. Lemma Z and Theorem E are proved on paper; they concern
$\mathbb Z_N$ and the **exact** tiling (T) only.* Proposition 2 forces $\hat a$ to vanish on a set of
characters carrying a large sum in (2). A Sidon set has few spectral zeros, and (i) bounds each
term of (2); together these contradict (2) when $k$ is large.

**Lemma Z (zeros of a Sidon set).** Let $G$ be a finite abelian group of order $N$, $A\subseteq G$
with $|A|=k$ whose differences $a-a'$, $a\ne a'$, are distinct, and $\chi$ a character of order $n>1$.
If
$$k\,\varphi(n)\ >\ \sum_{d\mid n,\ \mu(d)=-1}\frac nd\Bigl(\frac{Nd}{n}-1\Bigr),
 \qquad\text{in particular if }\ k\,\varphi(n)\ \ge\ N\,2^{\omega(n)-1}, \tag{Z}$$
then $\hat a(\chi)\ne0$. Consequently, in $G=\mathbb Z_N$ the number of characters at which $\hat a$
vanishes is less than $\tau(N)\,2^{\omega(N)-1}N/k$, which is $N^{1/2+o(1)}$ when $k\ge c\sqrt N$.

**Proof.** The characters of order $n$ in $C=\langle\chi\rangle$ are $\chi^u$, $\gcd(u,n)=1$. The
number $\hat a(\chi)=\sum_{a\in A}\chi(a)$ lies in $\mathbb Q(\zeta_n)$, and the automorphism
$\zeta_n\mapsto\zeta_n^u$ maps it to $\hat a(\chi^u)$; so the $\hat a(\chi^u)$ vanish together. By
Möbius inversion over the divisors $d$ of $\gcd(u,n)$, with $u$ running modulo $n$,
$$\sum_{\gcd(u,n)=1}|\hat a(\chi^u)|^2=\sum_{d\mid n}\mu(d)\sum_{\psi\in\langle\chi^d\rangle}|\hat a(\psi)|^2 .$$
The subgroup $H_d=\langle\chi^d\rangle$ has order $n/d$, and its annihilator $K_d\le G$ has order
$Nd/n$. By orthogonality,
$\sum_{\psi\in H_d}|\hat a(\psi)|^2=\frac nd\,\#\{(a,a')\in A^2:a-a'\in K_d\}=\frac nd\,(k+m_d)$, where
$m_d$ is the number of ordered pairs $a\ne a'$ with $a-a'\in K_d$. Each nonzero element of $K_d$ is
such a difference at most once, so $0\le m_d\le Nd/n-1$. Since $\sum_{d\mid n}\mu(d)\,n/d=\varphi(n)$,
dropping the terms $\frac nd m_d\ge0$ with $\mu(d)=1$ gives
$$\sum_{\gcd(u,n)=1}|\hat a(\chi^u)|^2\ \ge\ k\,\varphi(n)-\sum_{\mu(d)=-1}\frac nd\Bigl(\frac{Nd}n-1\Bigr)\ >\ 0 ,$$
so not all, hence none, of the conjugates vanish. For the second form of (Z): $n>1$ has
$2^{\omega(n)-1}$ divisors with $\mu(d)=-1$, and each term $\frac nd(\frac{Nd}n-1)=N-\frac nd$ is
below $N$. In $\mathbb Z_N$ there are $\varphi(n)$ characters of each order $n\mid N$; zeros occur
only at orders $n>1$ with $\varphi(n)<N\,2^{\omega(n)-1}/k\le N\,2^{\omega(N)-1}/k$, and there are
$\tau(N)-1$ orders $n>1$. ∎

For a set $A$ in $\mathbb Z_N$ write $Z(N,k)$ for the number of $j\ne0$ whose order $n=N/\gcd(j,N)$
fails the first inequality of (Z) with $k=|A|$; by the lemma, $\hat a$ has at most $Z(N,|A|)$ zeros
off the trivial character.

**Theorem E (no exact tiling for large $k$).** Let $(A,X,Y)$ in $\mathbb Z_N$ satisfy (i) and (T),
with $|A|\ge2$ and $Y\ne\emptyset$; (ii)–(iv) are not needed. Put $n_0=|A|+|X|+|Y|$,
$E=\mathbb Z_N\setminus(\{0\}\cup D_A\cup D_X\cup D_Y)$, $B=n_0-1+|E|$ and $\gamma=(1+\sqrt5)/2$. Then
$$N\Bigl(|Y|-\frac{|Y|}{|A|}\Bigr)^2\ \le\ Z(N,|A|)\;\gamma^2B^2 . \tag{6}$$
In the balanced case $|A|=|X|=|Y|=k$, $N=3k^2$, one has $|E|=3k-1$, $B=6k-2$, and (6) reads
$3k^2(k-1)^2\le Z(3k^2,k)\,\gamma^2(6k-2)^2$. This fails, so **no balanced system with (i) and (T)
exists in $\mathbb Z_{3k^2}$**, for every prime $k\ge97$, for every $k\ge100$ with
$48\,\tau(9k^4)\le k$ ($\tau$ the number of divisors), hence for every $k\ge131{,}606{,}784$; and, by an
exact evaluation of (6) at the finitely many remaining $k$, for every $k\ge2$ outside an explicit set
$U$ of 2,526 integers with $\max U=380{,}380$ (Corollary E′ below).

**Proof.** By (i), $r_{A-A}+r_{X-X}+r_{Y-Y}=n_0\,1_{\{0\}}+1_{D_A\sqcup D_X\sqcup D_Y}
=(n_0-1)1_{\{0\}}+1_G-1_E$. Taking transforms at $\chi\ne1$,
$|\hat a|^2+|\hat x|^2+|\hat y|^2=n_0-1-\widehat{1_E}(\chi)\le B$, so $|\hat x|^2+|\hat y|^2\le B$.
Since $X\cap Y=\emptyset$, $\hat w=\hat x+\hat y$ and
$$\bigl||\hat w|^2-|\hat x|^2\bigr|=\bigl||\hat y|^2+2\operatorname{Re}\hat x\overline{\hat y}\bigr|
 \le|\hat y|^2+2|\hat x||\hat y|\le\gamma B ,$$
because $\sin^2\theta+\sin2\theta=\tfrac12+\sin2\theta-\tfrac12\cos2\theta\le\tfrac12+\tfrac{\sqrt5}2$.
By (2) the squares of these quantities, summed over the nontrivial zeros of $\hat a$, are at least
$N(|Y|-|Y|/|A|)^2$; by Lemma Z there are at most $Z(N,|A|)$ such zeros. This is (6). In the balanced
case $|D_A|+|D_X|+|D_Y|=3k(k-1)$, so $|E|=3k^2-1-3k(k-1)=3k-1$.

*Prime $k\ge5$.* The orders $n>1$ of the characters of $\mathbb Z_{3k^2}$ are $3,k,3k,k^2,3k^2$. For
$n=k^2$ and $n=3k^2$ the second form of (Z) holds ($k\cdot k(k-1)\ge3k^2$ and
$k\cdot2k(k-1)\ge2\cdot3k^2$, both for $k\ge4$), so
$Z\le\varphi(3)+\varphi(k)+\varphi(3k)=3k-1$, and (6) would give $3k^2(k-1)^2\le4\gamma^2(3k-1)^3$.
The quotient $3k^2(k-1)^2/(3k-1)^3$ is increasing for $k\ge2$ (its logarithmic derivative is
$\frac2k+\frac2{k-1}-\frac9{3k-1}>\frac4k-\frac9{3k-1}=\frac{3k-4}{k(3k-1)}>0$), and at $k=97$ it is
$260{,}140{,}032/24{,}389{,}000>10.66$, while $4\gamma^2=6+2\sqrt5<10.48$. So (6) fails for every prime $k\ge97$.

*General $k$.* A class of order $n>1$ counted in $Z(N,k)$ fails the first inequality of (Z), hence
the second: $\varphi(n)<N2^{\omega(n)-1}/k$. Both sides of $\sum_{n\mid N}2^{\omega(n)}=\tau(N^2)$ are
multiplicative and equal $2a+1$ at $N=p^a$, so
$$Z(N,k)<\frac N{2k}\bigl(\tau(N^2)-1\bigr),\qquad Z(3k^2,k)<\frac{3k}2\bigl(\tau(9k^4)-1\bigr) \tag{7}$$
(the right side is positive, so this also holds when $Z=0$). Let $k\ge100$ and $48\,\tau(9k^4)\le k$.
Then $Z(3k^2,k)<k^2/32$ by (7), and (6) would give $3k^2(k-1)^2<\frac{k^2}{32}\gamma^2(6k-2)^2$, that
is $96\bigl(\frac{k-1}{6k-2}\bigr)^2<\gamma^2$. But $\frac{k-1}{6k-2}$ increases with $k$, and at
$k=100$ the left side is $96\cdot99^2/598^2=940{,}896/357{,}604>2.631$, while
$\gamma^2=(3+\sqrt5)/2<2.619$. So (6) fails.

*The threshold by hand.* $\tau(9k^4)^2/k$ is the product over the primes $p$ of the local factors
$(4e+3)^2/3^e$ at $p=3$ and $(4e+1)^2/p^e$ at $p\ne3$, where $p^e\,\|\,k$. For $p\ge29$ the factor is
$1$ at $e=0$ and at most $25/p<1$ for $e\ge1$. For the nine smaller primes the largest values are
$169/8$ $(p=2,\ e=3)$, $49/3$ $(p=3,\ e=1)$ and $25/p$ $(e=1)$ for $p=5,7,11,13,17,19,23$; their
product is $56{,}639.2\ldots<239^2$. Hence $\tau(9k^4)\le239\sqrt k$ for every $k$, and
$48\,\tau(9k^4)\le k$ for every $k\ge(48\cdot239)^2=131{,}606{,}784$. ∎

**Corollary E′ (the complete list of undecided $k$).** *Paper proof together with an exact integer
computation (`tiling_threshold.py`).* Let $S=\{k\ge1:48\,\tau(9k^4)>k\}$ and let $U$ be the set of
$k\ge2$ at which (6) holds in the balanced case with the bound $Z(3k^2,k)$, that is, at which the
criterion decides nothing. Then $U\subseteq[2,99]\cup S$ by Theorem E, and

- $S$ has 60,308 elements, the largest being $77{,}597{,}520$;
- $U$ has 2,526 elements (`undecided_k.txt`): every $k$ in $[2,99]$ except $97$, and 2,429 composite
  values in $[100,\,380{,}380]$, namely 460 in $[100,10^3)$, 1,155 in $[10^3,10^4)$, 756 in
  $[10^4,10^5)$ and 58 in $[10^5,380{,}380]$; $\max U=380{,}380=2^2\cdot5\cdot7\cdot11\cdot13\cdot19$.

So no balanced system with (i) and (T) exists in $\mathbb Z_{3k^2}$ for any $k\ge2$ outside $U$, in
particular for any $k>380{,}380$.

*Why the enumeration of $S$ is complete.* Write $g(k)=\tau(9k^4)/k$, the product of the local
factors $(4e+3)/3^e$ at $p=3$ and $(4e+1)/p^e$ at $p\ne3$. For $p\ge7$ and $e\ge1$ the factor
$(4e+1)/p^e$ is below $1$ and decreases in $e$ and in $p$ (the ratio of consecutive values in $e$ is
$\frac{4e+5}{(4e+1)p}\le\frac9{35}$). So deleting from $k\in S$ the power of its largest prime
factor, when that prime is at least $7$, gives an element of $S$: every $k\in S$ is reached from its
$\{2,3,5\}$-part $m\in S$ by adjoining prime powers $p^e$, $p\ge7$, in increasing order of $p$,
passing through elements of $S$ only. The search does exactly this; at each node it runs through the
primes in increasing order and stops at the first $p$ for which $e=1$ fails, since then every
larger prime and every exponent fails. As $g\le3\cdot\frac52=\frac{15}2$, only primes below
$48\cdot5\cdot\frac{15}2=1800$ can be adjoined (the script lists the primes up to 1920 and would stop
with an error if the list were exhausted). The $\{2,3,5\}$-parts are searched with exponents up to
40; an exponent above 40 makes the local factor smaller than $2^{-30}$ while the others
contribute at most $\frac{15}2$. The script compares $S\cap[1,400{,}000]$ (42,080 elements) with a direct
sieve, checks (7) and the inclusion $U\cap[100,3000]\subseteq S$ against a computation of (6) for
every $k\le3000$ that does not use $S$, and compares its formula for $Z(3k^2,k)$ (which uses
$\sum_{d\mid n,\ \mu(d)=-1}\frac nd(\frac{Nd}n-1)=N2^{\omega(n)-1}-\frac12(\psi(n)-\varphi(n))$,
$\psi(n)=n\prod_{p\mid n}(1+\frac1p)$) with the definition for $k\le300$. Run as
`tiling_threshold.py direct 400000` it evaluates (6) at every $2\le k\le400{,}000$ without using $S$
and finds the same 2,526 values; so $S$ and its completeness are needed only for
$400{,}000<k<131{,}606{,}784$.

The file name `undecided_k.txt` records the sizes left by criterion (6). The subsequent
character-order argument excludes every one of them. [Proof for all sizes](EXACT_CYCLIC.md)

**What this does and does not say.** The exact form of the question of §6 has the answer no in
cyclic groups: $\hat a$ cannot vanish on a positive proportion of the characters, a Sidon set of
size $c\sqrt N$ has $N^{1/2+o(1)}$ spectral zeros. So for exact tilings the obstruction of
Proposition 2 is decisive outside the finite set $U$. The criterion (6) excludes no
$k\le96$. The [finite computation](NEAR_TILING.md) in §5 decides $k=4$ separately.
The following questions remain open.

- near-tilings. A realization of $\sqrt3$ needs (T) only up to $o(N)$ elements, and a defect of
  $\ell^1$ size of order $k$ already makes (1) uninformative (§3, Corollary). Lemma Z has no robust
  form here: the only lower bound its proof suggests is the norm, $\prod_u|\hat a(\chi^u)|^2\ge1$
  (a nonzero rational integer), which with $|\hat a|\le k$ gives no more than
  $|\hat a(\chi)|\ge k^{-(\varphi(n)-1)}$; nothing proved here prevents $|\hat a|^2<\delta k$ on a
  positive proportion of the characters;
- groups other than $\mathbb Z_N$ with small exponent, where (Z) fails for most characters;
- integer systems (§3, caveat), the three-type constant, and the 34 partitions.

Checks (`sidon_zeros.py`, `tilings_i.py`, `tiling_threshold.py`, standard library): the Möbius identity, the vanishing of
whole order classes, (Z) and the bound $Z(N,k)$ on 2,275 random maximal Sidon sets in $\mathbb Z_N$,
$6\le N\le120$ (floating point; 0 failures; 234 of the sets have a zero); the two pointwise bounds of
the proof at 9,000 characters of 150 random systems with (i); in exact integer arithmetic, the
balanced form of (6) is violated (so the system is excluded) for every prime $97\le k<6000$ and is not
violated for the 24 primes $k\le89$, and $Z(3k^2,k)\le3k-1$ for all primes $5\le k<6000$; the constants $940{,}896/357{,}604>\gamma^2$ and $56{,}639.2<239^2$, the set $S$ and
the set $U$ of Corollary E′, in exact integer or rational arithmetic (`tiling_threshold.py`, 35 s).
An exhaustive enumeration finds **no** system with (i) and (T) in
$\mathbb Z_N$ for $6\le N\le26$ (all size triples, three skipped as too large:
$(N,|A|,|X|,|Y|)=(24,3,3,2),(24,4,2,2),(25,5,2,1)$), so the chain of the proof could not be tested
on an actual system: no system with (i) and (T) is known at all.

<a id="4-degree-four-does-not-decide-heuristic-and-computation"></a>

## 4. The degree-four moment problem

For admissible systems in finite abelian groups of order $N=3k^2(1+o(1))$ with
$|A|=|X|=|Y|=k\to\infty$, put $(\alpha,\chi,\upsilon)=(\hat a,\hat x,\hat y)/\sqrt k$
on the nontrivial characters with the uniform probability.
Every subsequential limit of their joint laws is supported on
$$V=\bigl\{(\alpha,\chi,\upsilon)\in\mathbb C^3:\ |\alpha|^2+|\chi|^2+|\upsilon|^2=3,\quad
2\operatorname{Re}(\chi\bar\alpha)+\upsilon\bar\alpha=0\bigr\}.$$
The two finite mean-square discrepancies give tightness, both identities and convergence of all
moments through degree four along each weakly convergent subsequence.
[Compactness and moments](SMALL_SPECTRUM.md#the-limiting-moment-problem)

A moment of bidegree $(2,2)$ is a count of solutions of one of the 21 families of §2, divided by
$k^2$, minus $k^2/N=1/3$ for the trivial character; a moment of bidegree $(1,1)$ is an intersection
size divided by $k$. Lemma 1 therefore gives:

- fixed by (i): $E|\alpha|^2=E|\chi|^2=E|\upsilon|^2=1$; $E|\alpha|^4=E|\chi|^4=E|\upsilon|^4=\tfrac53$;
  $E|\alpha|^2|\chi|^2=E|\alpha|^2|\upsilon|^2=E|\chi|^2|\upsilon|^2=\tfrac23$;
  $E\alpha\bar\chi=E\alpha\bar\upsilon=E\chi\bar\upsilon=0$ (intersections have at most one element);
- fixed by (iii), (iv), (ii): $E\,\alpha^2\bar\chi^2=E\,\alpha^2\bar\chi\bar\upsilon
  =E\,|\alpha|^2\chi\bar\upsilon=-\tfrac13$;
- sign conditions: each of the 12 moments of the free families is real and at least $-\tfrac13$:
  $\alpha^2\bar\upsilon^2$, $\chi^2\bar\upsilon^2$, $|\alpha|^2\alpha\bar\chi$,
  $|\alpha|^2\alpha\bar\upsilon$, $|\chi|^2\chi\bar\alpha$, $\chi^2\bar\alpha\bar\upsilon$,
  $|\chi|^2\chi\bar\upsilon$, $\upsilon^2\bar\alpha\bar\chi$, $|\upsilon|^2\upsilon\bar\alpha$,
  $|\upsilon|^2\upsilon\bar\chi$, $\alpha|\chi|^2\bar\upsilon$, $\alpha\bar\chi|\upsilon|^2$.

These are all 6 + 15 monomials of bidegree $(2,2)$ and all of bidegree $(1,1)$.

**Result (exact).** There is a probability measure on $V$ with finite support satisfying all 16
equalities and 12 inequalities. It is stored in `moment_point.json` as seven orbits with rational
data: six with $\alpha\ne0$, each the set of points $(r,\ \pm(u\pm iv),\ \mp2u)$ with
$r=\sqrt{3-5u^2-v^2}$ and rational $u,v$, and one with $\alpha=0$, the point
$(0,\sqrt{3c},\sqrt{3(1-c)})$ with $c=4/13$ (the general form is
$(0,\sqrt{3c},\sqrt{3(1-c)}\,e^{\mp i\theta})$ with rational $\cos\theta$ and $\sqrt{c(1-c)}$). Its mass on $\{\alpha=0\}$
is $13/63$. `verify_moment_point.py` recomputes every moment from the points with
`fractions.Fraction`: it keeps odd powers of the irrational $r$ apart and checks that they cancel
within each orbit, checks the two identities of $V$ for every point, and compares with the required
values exactly. `moment_point.py` (HiGHS, then exact Gaussian elimination on the support) is how the
point was found; the verifier does not depend on it.

**What the grid LP is and what it implies.** `moment_lp.py` replaces "probability measure on $V$" by
"probability vector on a finite grid in $V$" (using the phase symmetry to make $\alpha\ge0$:
$41\times81$ points off $\{\alpha=0\}$, $41\times48$ on it), which turns the moment problem into a
linear program. Feasibility of the discretization proves feasibility of the moment problem, since a
discrete measure is a measure; the stored point is the exact form of this. An infeasible grid
would have proved nothing. On that grid the mass on $\{\alpha=0\}$ ranges over $[0.206,0.400]$
(floating point); these two numbers are properties of the grid, not bounds. Feasibility does **not**
show that any system, or sequence of systems, has these moments: the conditions are necessary
ones for the limit described above, through degree four. The conclusion is
negative: no inequality using only the listed fourth-order counts of Lemma 1, even combined with the two
pointwise identities, excludes the profile $(1,1,1)/\sqrt3$. Sixth-order counts are in a different
regime ($k^3\gg N$: the trivial character dominates and the remainder has no sign).

**Exact zeros and small coefficients.** A Sidon $k$-set satisfies
$\sum_{\chi\ne1}|\hat a|^2=Nk-k^2$ and
$\sum_{\chi\ne1}|\hat a|^4=N(2k^2-k)-k^4$. At $N\sim3k^2$ these moments give the
upper endpoint $2/5$ for the mass at $\alpha=0$ in a limiting law. For the lower endpoint,
$F=|\upsilon|^2+2\operatorname{Re}(\chi\bar\upsilon)$ has mean one, vanishes on $\{\alpha\ne0\}$,
and is at most $3(1+\sqrt5)/2$ on the limiting sphere. Hence the lower endpoint is
$(\sqrt5-1)/6$. Both endpoints are attained in the moment relaxation. In the cyclic model
Lemma Z bounds the proportion of *exact* zeros by $o(1)$; the positive-density assertion
concerns coefficients of size $o(\sqrt k)$.
[Proof and endpoint certificates](SMALL_SPECTRUM.md)

## 5. Small exact searches

`sat3.py` writes (i)–(iv) for columns in $\mathbb Z_N$ as clauses, with lower bounds on the sizes, and
calls cadical. Its model `p3tc` adds $X\cap Y=\emptyset$ and "no $x+x'=2a$"; by the proof of
Proposition 3 these are the only possible coincidences among the shift-2 differences, so with
$|A|,|X|,|Y|\ge k$ and $N=3k^2$ the solutions of `p3tc` are exactly the systems with (i)–(iv) and (T).
By §3 every solution is an admissible integer system with $L=N$, and not conversely: $A=\{0,6\}$,
$X=\{9,11\}$, $Y=\{10,11\}$ is admissible over the integers with $L=12$, but $0+0=6+6$ modulo 12 breaks (i)
(the regression case of `check_examples.py`, from entry 12818). `check_examples.py`
rechecks the stored witnesses in both readings: (i)–(iv) modulo $N$, and the definition over the
integers, with integer arithmetic.

| Search | Outcome |
|---|---|
| $(k,k,k)$ in $\mathbb Z_{3k^2}$, $k=2,3,4$ | exist. $N=12$: $A=\{0,3\}$, $X=\{9,11\}$, $Y=\{10,11\}$. $N=27$: $A=\{0,13,17\}$, $X=\{1,8,19\}$, $Y=\{0,1,3\}$. $N=48$: $A=\{0,2,5,27\}$, $X=\{3,7,15,45\}$, $Y=\{15,16,31,44\}$ |
| the same with the permitted coincidences forbidden (exact (T) with (i)–(iv)) | none for $k=2$ and $k=3$: UNSAT by cadical; and by exhaustive enumeration (`tiling_bruteforce.py`): with $0\in A$ and $|A|=|X|=|Y|=k$ there are 96 and 25,596 tilings (T), of which 32 and 108 have $A$ Sidon, and none satisfies (i)–(iv). These 25,692 tilings are the only exact instances of Proposition 2 at hand; its conclusions hold on each (in particular each has a nontrivial zero of $\hat a$) |
| exact (T) with (i), $k=4$, $N=48$ | excluded on paper. Among all 10,214,400 ordered Sidon pairs $A,Y$ containing zero with disjoint internal differences, none has $Y-A=A-Y$. [Proof and exact check](EXACT_CYCLIC.md) |
| Maximum shift-2 coverage with (i)–(iv), $k=4$, $N=48$ | 41 of 48. All 9,216 admissible triples lie in twelve affine orbits. [Witness and exhaustive counts](NEAR_TILING.md) |
| $(5,5,5)$ at $N=67,71,75,79$ | **none**: 0 labelled triples with (i)–(iv) at each $N$ by exhaustive enumeration (t-e264bde10d). At $N=75$ two independent programs agree, and both reproduce the $k=2,3,4$ rows above. The 300 s cadical runs had timed out. [Method and counts](ADMISSIBLE_555.md) |
| largest total found in $\mathbb Z_N$, $N=25,31,37,41$ (earlier runs, not part of Reproduction) | $9,10,11,11$; the next value undecided in 200 s. The witnesses returned in those runs had $|A|\le2$, which is not forced: at $N=31$ the total 10 is also reached with $|A|=3$, by $A=\{0,7,12\}$, $X=\{10,12,13,21\}$, $Y=\{13,23,27\}$ (found by the reviewer, entry 12892; rechecked by `check_examples.py`) |

The earlier $N=48$ example covers 37 residues. The maximum is 41, and the
attained coverages are 37, 38, 39 and 41. The asymptotic constant remains open.
The earlier time-limited solver searches used a 4-core shared machine.
[Exact counts and reproduction](NEAR_TILING.md) · [Solver log](undecided.log)

Section 3a excludes exact tilings with (i) for every $k$ outside $U$, and the
[balanced exact tiling theorem](EXACT_CYCLIC.md) covers all $k\ge2$.
The earlier `tilings_i.py` search found no triples with (i) and (T) among the sizes it
enumerated for $6\le N\le26$ (three size triples skipped). At $k=4$ criterion (6)
holds ($Z(48,4)=31$). The coverage enumeration independently excludes an exact tiling
there, since (T) makes all three shift-2 lists disjoint and therefore implies (ii)–(iv).

## 6. Where it stops

- No construction above $\sqrt2$: the slice method cannot give one (§1), and none was found.
- No bound below $\sqrt3$: pair counting, the joint packing test and all fourth-order counts are
  consistent with $(1,1,1)/\sqrt3$ (§1, §4).
- The three-type constant is undecided. The 34 partitions and t-6e4b61e654 are undecided and are
  not addressed by anything here; the worst partition $04|15|2|3|6|7$ has six types, and the three
  types of this note are a sub-configuration of it used as a calibration only.
- Everything in §3 is in the cyclic model; by the caveat there it gives no bound for integer systems.

A sequence approaching $\sqrt3$ in the group model has nearly full shift-two coverage and
almost all of $X-Y$ in $D_X\cup D_Y$. Its first set also needs $|\hat a|=o(\sqrt k)$
at a positive proportion of the frequencies. This applies to unequal sizes approaching
the same total bound. [Quantified small-coefficient condition](SMALL_SPECTRUM.md)

Section 3a bounds the number of exact spectral zeros of a Sidon set of size comparable to
$\sqrt N$ in $\mathbb Z_N$. The exact balanced tiling is excluded for every $k\ge2$.
[Balanced exact tiling theorem](EXACT_CYCLIC.md)

At prime block size $p$ the exclusion holds in every abelian group of order $3p^2$.
In $C_3\times\mathbb F_p^2$ for $p\ge5$, condition (i) bounds the exact zeros of each
set's Fourier transform by $(p-1)^2/2$. Thus in any admissible sequence here with
$p\to\infty$, the lower limit of the fraction of nontrivial characters with
$0<|\widehat{1_A}|\le p^{1/4}$ is at least $(\sqrt5-2)/6$.
[Prime-size tilings and the zero bound](PRIME_TILINGS.md)

It remains open whether a growing Sidon set whose internal differences occupy one cell of a
near-partition can attain the required small-coefficient proportion. Every admissible sequence at the finite-group bound requires at least $(\sqrt5-1)/6$, and the quartic constraints
allow it. A smaller upper bound from additional structure would exclude saturation. Transferring
a finite-group exclusion to the integer windows and treating the six types of the worst
partition would still be required for t-6e4b61e654.
[Finite inequalities and limiting moment problem](SMALL_SPECTRUM.md)

## Reproduction

From the repository root. Seeds are fixed; times are on a loaded 4-core machine. `sat3.py` needs
`cadical` on the PATH (it ships with the Lean toolchain); `moment_lp.py` and `moment_point.py` need
NumPy and SciPy; the other scripts use the standard library only.

```sh
D=experiments/erdos530/upper-block-34/three-type
python3 -IB $D/baselines.py                 # budgets 3,0,3,0,2,0,1,0; packing; 5 Ruzsa instances (< 1 s)
python3 -IB $D/verify_conditions.py 1       # seed 1; 7 lines, each "mismatches 0" (12-25 s)
python3 -ISB $D/small_spectrum.py           # exact finite Fourier checks and shrinking-cutoff inequality
python3 -ISB $D/spectrum_endpoints.py       # both endpoints over Q(sqrt(5))
python3 -IB $D/verify_moment_point.py       # "all 16 equalities and 12 inequalities hold exactly" (< 1 s)
p=$(mktemp) && python3 -IB $D/moment_point.py "$p" && python3 -IB $D/verify_moment_point.py "$p"   # regenerate and recheck (10 s)
python3 -IB $D/moment_lp.py                 # min z 0.2060..., max z 0.3999... (3 s)
python3 -IB $D/check_examples.py            # four lines "admissible: True  (i)-(iv) mod N: True", "regression ... OK", "unbalanced N=31 ... OK", four lines "Prop 3 ... OK" (< 1 s)
python3 -IB $D/sat3.py p3c 12 2,2,2 100     # SAT with the sets of §5
python3 -IB $D/sat3.py p3c 27 3,3,3 100     # SAT
python3 -IB $D/sat3.py p3c 48 4,4,4 300     # SAT (10-80 s)
python3 -IB $D/sat3.py p3tc 12 2,2,2 100    # UNSAT
python3 -IB $D/sat3.py p3tc 27 3,3,3 100    # UNSAT (the four small runs: 10 s together)
python3 -IB $D/tiling_bruteforce.py 2       # "tilings (T): 96; of these with A Sidon: 32; of these satisfying (i)-(iv): 0; Proposition 2 confirmed on 96 of 96 tilings (T)"
python3 -IB $D/tiling_bruteforce.py 3       # "tilings (T): 25596; of these with A Sidon: 108; of these satisfying (i)-(iv): 0; ... 25596 of 25596 tilings (T)" (15-30 s)
python3 -IB $D/sidon_zeros.py 1             # part 1: 2275 sets, 0 failed checks, 234 with a zero; part 2: the 24 primes <= 89 not excluded, 1042 values k <= 3000 not excluded, smallest excluded 97; part 3: 0 failures (15 s)
python3 -IB $D/tiling_threshold.py          # part 1: True, True; part 2: S has 60308 elements, largest 77597520, sieve agrees; 56639.207 < 57121; part 3: 0 mismatches, 1042 values <= 3000, 0 violations; 2526 undecided, largest 380380; "undecided_k.txt equals the computed list: True" (35 s; with the argument "write" it rewrites the list)
python3 -IB $D/tiling_threshold.py direct 400000   # "2526 undecided, largest 380380; equals undecided_k.txt up to 400000: True; stored values above 400000: 0" (20 s)
python3 -IB $D/tilings_i.py                 # "systems with (i) and (T) in Z_N, 6 <= N <= 26, 0 in A: 0", three skipped triples (2 s)
python3 -IB $D/sat3.py p3c 75 5,5,5 300     # UNKNOWN within 300 s (also N = 67, 71, 79); decided by the enumeration below
gcc -O2 -o "$TMPDIR/akkk" $D/admissible_kkk.c && "$TMPDIR/akkk" 75 5      # "labelled admissible triples: 0" (30-60 s); with 12 2, 27 3, 48 4 it prints the NEAR_TILING tables
gcc -O2 -o "$TMPDIR/akkkx" $D/admissible_kkk_x.c && "$TMPDIR/akkkx" 75 5   # independent program: "labelled admissible triples: 0" (3 min)
python3 -ISB $D/exact_cyclic.py             # all 2,526 old exceptions and the necessary (A,Y) pairs for k <= 4
python3 -ISB $D/prime_tilings.py            # mixed-character zeros, small groups and the plane direction bound
python3 -ISB $D/direct_factor.py            # = direct_factor.log; k <= 30 totals: 214 groups, cyclic 29, criterion 45, enumeration 8, prime 7, two_torsion 20, open 105 (10 s)
scripts/check.sh
```

`sat3.py MODEL N TARGET [seconds]`: MODEL `p3c` (three types, columns modulo $N$), `p3i` (integers in
$[0,N)$), `p3tc` (exact (T): also $X\cap Y=\emptyset$ and no $x+x'=2a$), `p2c`/`p2i` (the merged
system $(04)|(26)$); TARGET a total, or lower bounds `a,x,y`. It prints `SAT` with the sets, `UNSAT`,
or `UNKNOWN` when the time limit is reached. The `.log` files beside the scripts are the outputs of
the commands above from the run recorded here.
