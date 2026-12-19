# DENSITY3 Theorem A with cross-block edges (Erdős #530, BOUND part P6b)

[DENSITY3](DENSITY3.md) proves Theorem A for *block layouts* under (H1) "every edge has both ends in one block", (H2) "no triples" and (H3) "every edge pair has initial load at most $T'$". This note drops (H1). Notation is DENSITY3's: $U$ is the final live set, $n=|U|$, $E$ is the final edge set, $\Delta$ is the largest final degree, $b$ is the number of blocks, $W=\max_jW_j$, and $r_j,R,N,Q_a,Q_d$ are as defined there.

**Relaxed hypothesis (H1$_\varepsilon$).** The blocks, indices and widths are as in DENSITY3: $C=\bigcup_j(Ra_j+B_j)$, with $(a_j)$ Sidon with doubles, $B_j\subseteq[0,W_j]$ and $R>2W$. In the final state at most $\varepsilon n$ edges join two different blocks. Write $E_\times$ for these *cross edges*, $c=|E_\times|\le\varepsilon n$, and $E_{\rm in}=E\setminus E_\times$. Let $n_{\max}$ be the largest number of live sites in one block, and $\Delta_\times$ the largest number of cross edges at one site. (H2) is kept. (H3) is used in two forms:

- (H3) as in DENSITY3: every edge, cross edges included, has initial load at most $T'$;
- (H3$_{\rm in}$), weaker: every *within-block* edge has initial load at most $T'$. Nothing is assumed about cross edges.

## Results

- **[paper proof]** Lemma 1 and Lemma 3 of DENSITY3 hold verbatim without (H1). Cross edges add a term $2Q_d^{\times,\rm nn}$ to the cross part of $\sum_\delta R(\delta)^2$, and the $4Q_d$ already on the right-hand side absorbs it (Lemma 3′).
- **[paper proof] Theorem A′.** Under (H1$_\varepsilon$), (H2) and (H3), Theorem A holds unchanged for **every** $\varepsilon$:
  $$n\le\max\Bigl(\sqrt{12M/b},\ \bigl(16M(V+2\Delta T')\bigr)^{1/3}\Bigr)(1+o(1)).$$
  The number of cross edges never enters. Only their initial loads do, through (H3).
- **[paper proof] Theorem A″.** Under (H1$_\varepsilon$), (H2) and (H3$_{\rm in}$),
  $$n\le\max\Bigl(\sqrt{12M/b},\ \bigl(32M(V+2\Delta T')\bigr)^{1/3},\ \sqrt{256\,\varepsilon\,M\,n_{\max}/n}\Bigr)(1+o(1))\ \le\ \max\Bigl(\dots,\ 16\sqrt{\varepsilon}\,m\Bigr)(1+o(1)).$$
  At $\varepsilon=0$ the third term vanishes and the proof below gives DENSITY3's constant 16 (the 32 only comes from splitting off the $\varepsilon$ term).
- **[paper proof] Theorem B′.** With cross edges, Theorem B's shape step becomes $R(\delta)\le T-1+4\Delta_\times+\sigma^2/2$. For the wheels $t_{\rm in}$ lying inside one block, $t_{\rm in}^3\le\sigma^2(T+4\Delta_\times+\sigma^2/2)M/360\,(1+o(1))$. Also $t\le t_{\rm in}+c$, since vertex-disjoint wheels that meet two blocks use distinct cross edges.
- **[exact computation]** `density4_cross.py` replays all eleven host rows of `density3_check.py` and asserts every step. All of them have $c=0$, so the terminal inequality is asserted at $\varepsilon=0$. To exercise the cross-edge terms, the six rows with $b\ge2$ are also re-checked with $\lceil\varepsilon n\rceil$ seeded random cross edges added ($\varepsilon=0.05,\ 0.25$), on the combinatorial statements (see below).
- **[open]** Everything DENSITY3 lists as open stays open: a single near-Sidon block carrying $\Theta(n)$ wheels, hosts that are not block layouts, and DENSITY2's $(\log m)^{-1/3}$. This note closes none of them. Allowing cross edges does not enlarge what Theorem A excludes beyond 19/24. It shows that the 19/24 barrier for block layouts does not depend on (H1).

## Proofs

**Lemma 1′ (four-sets across blocks).** DENSITY3's Lemma 1 is pure arithmetic and uses no edges: a four-set of $U$ lies in one block, or it is $\{x_1,x_3\}\subset$ block $i$ and $\{x_2,x_4\}\subset$ block $j\ne i$ with $x_1-x_3=x_4-x_2$. In the second case the two *within-block pairs* $\{x_1,x_3\},\{x_2,x_4\}$ have equal difference, and the other four pairs join blocks $i$ and $j$. By (H2) the four-set is alive iff none of its six pairs is an edge. Without (H1) the four cross pairs may now be edges. $\square$

Call a cross four-set *nn* if both its within-block pairs are nonedges. Let $Q_a^\times$ be the alive cross four-sets (all are nn) and $Q_d^{\times,\rm nn}$ the dead nn cross four-sets. Such a four-set dies only through a cross edge.

**Lemma 3′.** $\displaystyle\frac{N^2}{W}\le\sum_\delta R(\delta)^2\le 3N+4Q_a+4Q_d.$

*Proof.* Cauchy–Schwarz over $\delta\in[1,W]$ gives the left inequality. Expand $\sum_\delta R^2=\sum_j\sum_\delta r_j^2+\sum_{i\ne j}\sum_\delta r_ir_j$.

- *Cross part.* An ordered pair of equal-difference nonedges, one in block $i$ and one in block $j\ne i$, is the pair of within-block pairs of exactly one nn cross four-set (Lemma 1′). Each nn cross four-set arises from exactly two ordered pairs. So the cross part equals $2(Q_a^\times+Q_d^{\times,\rm nn})$. DENSITY3 had $Q_d^{\times,\rm nn}=0$ by (H1).
- *One block.* This is unchanged from DENSITY3, since four-sets inside one block contain no cross pair: at most $3N+4Q_a^{\rm in}+4Q_d^{\rm in}$.

Within-block and cross four-sets are disjoint classes, so $Q_d^{\rm in}+Q_d^{\times,\rm nn}\le Q_d$ and $Q_a^{\rm in}+Q_a^\times=Q_a$. The sum is at most $3N+4Q_a^{\rm in}+4Q_d^{\rm in}+2Q_a^\times+2Q_d^{\times,\rm nn}\le3N+4Q_a+4Q_d$. $\square$

**Lemma 2′ (loads).** Lemma 2 of DENSITY3 uses only termination and (H2): $4Q_a<nV$. For $Q_d$, every dead four-set of $U$ contains an edge, so
$$Q_d\ \le\ \sum_{e\in E_{\rm in}}\ell_0(e)+\sum_{e\in E_\times}q(e),$$
where $\ell_0(e)$ is the initial load and $q(e)$ the number of four-sets of $U$ containing $e$. Under (H3) this is at most $|E|T'$, exactly as before. Under (H3$_{\rm in}$), $q(e)\le2(n_{\max}-1)$ for a cross edge $e=\{x,y\}$ with $x$ in block $i$ and $y$ in block $j$. By Lemma 1′, $e$ is a cross pair of a cross four-set $\{x,x',y,y'\}$ with $x'\in U$ in block $i$ and $y'$ in block $j$. Either $e$ is a sum pair ($x+y=x'+y'$) or a difference pair ($x-y'=x'-y$). In each case $x'$ determines $y'$, so there are at most $2(n_i-1)$ such four-sets. Hence $Q_d\le|E_{\rm in}|T'+2c\,n_{\max}$. $\square$

**Theorem A′/A″.** Apply Lemma 3′ to the $b$ blocks considered, each with at least $2\Delta+2$ live sites (a cross edge to a block outside the collection is in no four-set of the collection). DENSITY3's two set-up facts are unchanged:

- $N\ge\sum_j\binom{n_j}2-|E_{\rm in}|\ge n^2/(2b)-(\Delta+1)n/2\ge n^2/(4b)$. Cross edges only help here.
- $M\ge2Wb^2(1-o(1))$.

Put $X=nV+4\cdot(\text{bound on }Q_d)$. Under (H3), $X\le nV+4|E|T'\le n(V+2\Delta T')$, which is DENSITY3's $X$, and its two cases give Theorem A word for word. Under (H3$_{\rm in}$), $X\le n(V+2\Delta T'+8\varepsilon n_{\max})$, using $|E_{\rm in}|\le|E|\le\Delta n/2$ and $c\le\varepsilon n$.

- If $3N\ge X$: $N\le6W$ and $n^2\le12M/b\,(1+o(1))$, as before.
- Otherwise $n^4/(16b^2)\le N^2\le2XW$, so $n^3\le16M(V+2\Delta T'+8\varepsilon n_{\max})(1+o(1))$. If $8\varepsilon n_{\max}\le V+2\Delta T'$, then $n^3\le32M(V+2\Delta T')(1+o(1))$. Otherwise $n^3\le256\,\varepsilon M n_{\max}(1+o(1))$, that is $n^2\le256\,\varepsilon M\,n_{\max}/n\le256\,\varepsilon M$. With $m=\sqrt M$ this gives $n\le16\sqrt\varepsilon\,m$. $\square$

**Theorem B′.** Take a within-block nonedge pair $p=\{x_1,x_3\}$ in block $i$ with difference $\delta$. By Lemma 1′, $R(\delta)-r_i(\delta)$ counts the nn cross four-sets through $p$. The alive ones number at most $T-1$ (Lemma 2: the pair load stays below $T$). A dead one contains a cross edge at $x_1$ or $x_3$, say $\{x_1,y\}$. Then $y$ is $x_2$ or $x_4$, and the fourth site is determined. So there are at most $2(\deg_\times x_1+\deg_\times x_3)\le4\Delta_\times$ dead ones, and $R(\delta)\le T-1+4\Delta_\times+\sigma^2/2$. The rest is DENSITY3's Theorem B proof, applied to the $t_{\rm in}$ wheels inside one block. $\square$

## Exponents at $L=\lceil m^{1/8}\rceil$

Both tables have $V=\Theta(L^3)$, $T=\Theta(L^2)$ and $T'\le T+O(L)$. So $(M(V+2\Delta T'))^{1/3}=\Theta(m^{19/24})$ for $\Delta=O(L)$, as in DENSITY3. Take $\varepsilon=\varepsilon(m)=m^{-\gamma}$, $\gamma\ge0$.

| table | $\varepsilon=0$ | Theorem A′ (H3), any $\varepsilon$ | Theorem A″ (H3$_{\rm in}$), dense branch | below $m^\alpha$ ($\alpha<1$) iff | stays at $m^{19/24}$ iff |
|---|---|---|---|---|---|
| ordinary ($T=L^2$, $V=L^3$) | $\Theta(m^{19/24})$ = Theorem A | $\Theta(m^{19/24})$ | $O(m^{\max(19/24,\,1-\gamma/2)})$ | $\gamma\ge2-2\alpha$ | $\gamma\ge5/12$ |
| final ($T=16L^2$, $V=1024L^3$) | $\Theta(m^{19/24})$ = Theorem A | $\Theta(m^{19/24})$ | $O(m^{\max(19/24,\,1-\gamma/2)})$ | $\gamma\ge2-2\alpha$ | $\gamma\ge5/12$ |

The near-Sidon branch $\sqrt{12M/b}$ does not depend on $\varepsilon$ in either theorem. With balanced blocks ($n_{\max}=O(n/b)$), the third term of A″ improves to $O(\sqrt{\varepsilon M/b})$, at most a constant times the first term. So for balanced layouts cross edges cost nothing even under (H3$_{\rm in}$). In A″ the largest $\varepsilon$ that keeps the bound below $m^\alpha$ is $\varepsilon=\Theta(m^{2\alpha-2})$. A fixed $\varepsilon>0$ gives only $n\le16\sqrt\varepsilon\,m$, which beats the Sidon barrier $(2\sqrt2+o(1))m$ by a constant factor only when $\varepsilon<1/32$, not in the exponent.

**Comparison with the elementary bounds of 51992** [paper proof, arithmetic only]. Identify the $k$ pools with the $b$ blocks and the pattern width $H$ with $W$. Wheels are vertex-disjoint, so $t\le n/6$, and A′ gives $t\le\frac16\max(\sqrt{12M/k},(16M(V+2\Delta T'))^{1/3})$. At $L=\lceil m^{1/8}\rceil$ (so $T=\Theta(m^{1/4})$):

- $t\le kT$ is weaker than A′ exactly when $kT\gg\max(\sqrt{M/k},m^{19/24})$, that is when $k\gg m^{13/24}$. (The first term needs $k\gg(M/T^2)^{1/3}=m^{1/2}$, and the second needs $k\gg m^{19/24-1/4}=m^{13/24}$.)
- $5t\le(T+O(\Delta))H$ is weaker than A′ when $HT\gg\max(\sqrt{M/k},m^{19/24})$. With $H=W\le M/(2k^2)$ this holds when $H\gg m^{13/24}$ and $k\ge M/(HT)^2$ (so that $\sqrt{M/k}\le HT$).

So the bound beats both elementary bounds in the range $k,H\gg m^{13/24}$. DENSITY2 ($k\approx m^{13/24}$ pools of width $\approx$ its $W_0$) sits at the edge of that range, and there all three bounds meet at $m^{19/24}$ up to logs. For $k=O(1)$ or $H=O(T)$ the elementary bounds are stronger, and A′/A″ add nothing there. This is the same comparison as for DENSITY3's Theorem A: allowing cross edges changes none of it under (H3), and under (H3$_{\rm in}$) only through $\varepsilon\ge m^{-5/12}$.

## [exact computation] `density4_cross.py`

It imports `density3_check.py` (unchanged) for the eleven rows, their block maps and the lex refinement. For each edge set it asserts:

- (L1) every four-set of $U$ meeting two blocks is 2+2, its within-block pairs have equal difference, and it is alive iff no pair is an edge;
- (L3) the cross identity $\sum_{i\ne j}\sum_\delta r_ir_j=2(Q_a^\times+Q_d^{\times,\rm nn})$ and $\sum_\delta R^2\le3N+4Q_a+4Q_d$, with $N^2\le W_{\max}\sum_\delta R^2$;
- (Qd) $Q_d\le\sum_{E_{\rm in}}\ell_0+\sum_{E_\times}q(e)$ and $q(e)\le2(n_{\max}-1)$;
- (B) for every within-block nonedge pair: the nn cross four-sets through it number exactly $R(\delta)-r_i(\delta)$, and the dead ones number at most $2(\deg_\times a+\deg_\times b)$.

On the real (terminal) rows it also asserts (A): pair loads $<T$, site loads $<V$, and $\sum_\delta R^2<3N+nV+4|E_{\rm in}|T'_{\rm in}+8c\,n_{\max}$, where $T'_{\rm in}$ is the largest initial load of a within-block edge in the row.

All eleven accepted rows have $c=0$. The random cross edges (seeds 1 and 2) are added to the terminal edge set. That set is not terminal, so only (L1), (L3), (Qd), (B) are asserted on it. In the DENSITY rows they create 2–483 dead nn cross four-sets per row, and the identity in (L3) holds with those terms. In the two-block DENSITY2/DENSITY2_TIES rows no random cross edge lies in any four-set of $U$ (column "max q(e)" is 0): there the radix $R$ is so large that $U$ has no cross four-sets at all.

Excerpt (full table in the log):

| host | L | table | edge set | b | n | c | Qa | Qd | alive cross | dead cross nn | max q(e) / 2(n_max−1) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| DENSITY | 6 | final | terminal | 576 | 3456 | 0 | 828,000 | 1,656,000 | 828,000 | 0 | 0 / 10 |
| DENSITY | 6 | final | +random ε=0.05 | 576 | 3456 | 173 | 827,898 | 1,656,102 | 827,898 | 102 | 5 / 10 |
| DENSITY | 6 | final | +random ε=0.25 | 576 | 3456 | 864 | 827,517 | 1,656,483 | 827,517 | 483 | 5 / 10 |
| DENSITY helpers | 6 | ordinary | +random ε=0.25 | 45 | 230 | 58 | 2,944 | 5,981 | 2,944 | 31 | 5 / 10 |

The log ends with "All rows satisfy (L1), (L3), (Qd), (B); real rows also (A).". Runtime: 5 min 52 s wall on one core, with a peak RSS of 2.8 GB. Per-row times go to stderr, so the log is deterministic. A second run reproduced density4_cross.log byte for byte. [Checker](density4_cross.py) · [Output](density4_cross.log)
