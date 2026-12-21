# Poisson bound for pairs at a fixed distance in a uniform subset

**Theorem [proved on paper].** Let $X$ be a uniformly chosen $w$-subset of $\{0,\ldots,P-1\}$, where $P\ge2$ and $0\le w\le P$. For every integer $1\le\Delta<P$, set $N=N(\Delta)=|\{p:p,p+\Delta\in X\}|$ and $n=P-\Delta$. Each of the $n$ pairs has probability $w(w-1)/(P(P-1))$ of being selected, so $\mu=\mathbb E N=nw(w-1)/(P(P-1))$. Then for every integer $m\ge1$ and every real $\lambda\ge0$,
$$
\mathbb E[(N)_m]\le\mu^m,\qquad
\mathbb E e^{\lambda N}\le\exp\{\mu(e^\lambda-1)\}.
$$
Here $(a)_m$ is the falling factorial, zero for $m>a\ge0$. This settles (F) and (Poi) in [DENSITY4_POISSON](DENSITY4_POISSON.md). The comparison works because the $\Delta$ residue classes form paths whose lengths differ by at most one.

## Balancing path lengths

For a graph $G$ on $P$ vertices, let $e_G(S)$ count the edges with both endpoints in $S$. Define
$$
Z_G(x,y)=\sum_{S\subseteq V(G)}x^{|S|}(1+y)^{e_G(S)}.
$$
The coefficient of $x^w y^m$ is $\binom Pw\mathbb E\binom{e_G(X)}m$. The polynomial multiplies over disjoint unions. Write $Z_s$ for the polynomial of a path on $s$ vertices, with $Z_0=1$ and $Z_1=1+x$. Write $A\succeq B$ when every coefficient of $A-B$ is nonnegative.

**Lemma [proved on paper].** Let $1\le d\le P$. Among forests of $d$ nonempty paths on $P$ vertices, a forest whose component sizes differ by at most one minimizes $Z_G$ coefficient by coefficient. Component size counts vertices, including a single isolated vertex.

*Proof.* For $s\ge1$, the contribution from subsets of the $s$-vertex path containing its last vertex is $Z_s-Z_{s-1}$. Adjoining a new vertex would multiply $Z_s$ by $1+x$ if the vertex were isolated. Joining it to the last vertex adds $xy(Z_s-Z_{s-1})$, since selecting both endpoints gives one extra factor $1+y$. Thus
$$
Z_{s+1}=(1+x+xy)Z_s-xy Z_{s-1}.
$$

For $a\ge b\ge1$ put $D(a,b)=Z_{a+1}Z_{b-1}-Z_a Z_b$. At $b=1$ the adjoining-vertex identity gives $D(a,1)=xy(Z_a-Z_{a-1})\succeq0$. For $b\ge2$, insert the recurrence for $Z_{a+1}$ and $Z_b$. The terms containing $1+x+xy$ cancel, leaving
$$
D(a,b)=xy\bigl(Z_a Z_{b-2}-Z_{a-1}Z_{b-1}\bigr)=xy D(a-1,b-1).
$$
Induction gives $D(a,b)\succeq0$. In particular, if two component lengths are $u\ge v+2$, take $a=u-1$ and $b=v+1$. Replacing $(u,v)$ by $(u-1,v+1)$ decreases the product coefficientwise, also after multiplying by the other path polynomials. Each transfer strictly decreases the sum of the squared lengths. At termination the lengths differ by at most one, which determines their multiset from $P,d$. $\square$

## Comparison with a uniformly cut path

*Proof of the theorem.* Start with a single path on $P$ vertices. Keep a uniformly chosen $n$-subset of its $P-1$ edges, independently of $X$, and let $C$ count the kept edges with both endpoints in $X$. Each cut forest has $P-n=\Delta$ paths, including its isolated vertices. The distance-$\Delta$ graph on $\{0,\ldots,P-1\}$ is a union of precisely this many paths, already balanced. For each cut the lemma compares the coefficient of $x^w y^m$. Multiplying by $m!/\binom Pw$ and averaging over the cuts gives $\mathbb E[(N)_m]\le\mathbb E[(C)_m]$.

If $w\le1$ then $N=0$. Otherwise $N\le\min(n,w-1)$ since its selected edges form a forest on $w$ vertices. It suffices to take $1\le m\le\min(n,w-1)$. Conditional on $X$, every ordered $m$-tuple of distinct selected edges of the full path survives with probability $(n)_m/(P-1)_m$. The number $A$ of selected edges on that full path has the hypergeometric law with population $P$, $w-1$ marked and $w$ draws, by the run count in [DENSITY4_POISSON, Lemma 2](DENSITY4_POISSON.md#2-one-chain-is-hypergeometric). Counting ordered marked tuples among the draws gives $\mathbb E[(A)_m]=(w-1)_m(w)_m/(P)_m$. Hence
$$
\mathbb E[(N)_m]\le \mathbb E[(C)_m]
=\frac{(n)_m}{(P-1)_m}\frac{(w)_m(w-1)_m}{(P)_m}
\le\left(\frac{n}{P-1}\frac{w}{P}(w-1)\right)^m=\mu^m.
$$
For the last inequality, each factor $(n-i)/(P-1-i)$ is at most $n/(P-1)$, each $(w-i)/(P-i)$ is at most $w/P$, and $w-1-i\le w-1$ for $0\le i<m$. All denominators are positive. Finally, put $y=e^\lambda-1\ge0$ and expand $\mathbb E(1+y)^N$ in powers of $y$. Its coefficient of $y^m$ is at most $\mu^m/m!$, proving (Poi). $\square$

## Consequences for the cross-pool tail

**[proved on paper]** For $t\ge\mu>0$, Markov's inequality with $\lambda=\log(t/\mu)$ gives
$$
\Pr(N\ge t)\le e^{-\mu}(e\mu/t)^t .
$$
When $\mu=0$, $N=0$ deterministically.

Use the independent uniform pools and fixed rulers of [DENSITY4_TAIL, Theorem 3](DENSITY4_TAIL.md#step-3-the-union-bound-p). For a fixed pair in pool $j$, condition on that pool. The cross-pool sum $L'$ uses only positive gaps and has independent counts $N_{j'}$ with multiplicities $m_{j'}\in\{0,1,6\}$. Write $\bar\mu=w(w-1)/P$, let $H$ be a deterministic bound on the sum of multiplicities for every pair and every allowed realization of its own pool, and take $b=6$ in general or $b=1$ if every pair has $h_6=0$. Convexity gives $e^{s m_{j'}}-1\le (m_{j'}/b)(e^{sb}-1)$ for $s\ge0$. Applying (Poi) pool by pool and multiplying yields
$$
\mathbb E[e^{sL'}\mid\mathrm{pos}_j]\le\exp\!\left(\frac{\bar\mu H}{b}(e^{sb}-1)\right).
$$
If $\bar\mu H=0$, $L'=0$ almost surely. Otherwise, for $\theta\ge\bar\mu H>0$, set $bs=\log(\theta/(\bar\mu H))$. Markov gives $\Pr(L'\ge\theta\mid\mathrm{pos}_j)\le(e\bar\mu H/\theta)^{\theta/b}$ after dropping the factor $e^{-\bar\mu H/b}$. For $0<\theta<\bar\mu H$ the displayed power already exceeds one.

There are at most $18kw^2$ pairs. Summing the conditional bounds over the pairs of each pool and averaging gives failure probability at most $1/2$ when
$$
P\ \ge\ \min\left\{36kw^2\,\frac{w(w-1)H}{\theta},
 \frac{e\,w(w-1)H}{\theta}(36kw^2)^{b/\theta}\right\}.
$$
The first entry comes from the ordinary first-moment bound. The required powers in the second entry are now $6/\theta$ in general and $1/\theta$ for $h_6=0$.

**[exact computation]** The [recomputed table](density4_poisson_gen.log) gives integer sufficient $P$ and rounded $P/T$ for all 24 original rows, with $T=L^2$, $w=T-3$, $\theta=T/2$. It uses $H=6(k-1)$ in general and $H=k-1$ when $h_6=0$. For example, $L=10$, $k=2$ gives $P=15{,}214$ in general and $P=663$ for $h_6=0$, or $P/T=152.14$ and $6.63$. The previous sufficient ratios were about $762$ and $8.66$. Integer ceilings in the log are certified by bracketing $e$ between $\sum_{i=0}^{20}1/i!$ and that sum plus $1/20!$, then raising both bounds to the integer power $\theta$.

**[open]** BOUND P6 still requires control of the other load terms and the layout size. The worst-case multiplicity $H=6(k-1)$ still enters the positive-gap bound.

## Exact replay

[exact computation] The checker imports the accepted residue-chain distribution from [density4_tail.py](density4_tail.py). For each $2\le P\le80$, $1\le\Delta<P$, and $2\le w\le P$, it verifies the mean and both inequalities in the random-cut comparison for every $2\le m\le\max N$, by integer cross-multiplication. Higher orders vanish. It checks the zero distributions at $w=0,1$ and equality with the cut formula at $\Delta=1$. The grid through $P=60$ overlaps the earlier exhaustive check. The complete layers $61\le P\le80$ add 97,270 triples and 1,837,428 moment checks. Across the full grid all 2,666,705 moment checks passed.

Run `python3 -IB density4_poisson_gen.py` in this directory and compare stdout with the [saved log](density4_poisson_gen.log). The $P=80$ pilot took 6.35 seconds. Two full runs produced byte-identical logs in 106.40 and 104.03 seconds, with peak RSS 13,792 and 13,800 KiB respectively (GNU time).

## Sources and scope

For the surrounding Erdős problem, Phal–Gemini prove an upper coefficient below one. Bailleul–Riblet prove the lower coefficient $1/(3\sqrt3)$. The 3 October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ found in the available sources, followed by Park's proof. The comparison above concerns the fixed-distance count inside the P6 model. The literature check was limited to the supplied offline copies. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
