# How many labels do popular differences need?

For any $N$-point set of energy $o(N^3)$, a Freiman $2$-isomorphism into a group of order $O(N)$ can cover only $o(N)$ points. Theorem 1 extends this obstruction to approximate recovery of differences, even on pairs selected after seeing the map. Theorem 2 gives integer sets for which almost every pair has a popular difference and the popular differences themselves have bounded doubling. On these sets, recovering any fixed positive fraction of the differences of ordered pairs needs order $N^{3/2}/u$ labels, where $u$ can tend to infinity as slowly as desired. Proposition 2a gives the optimal recovery fraction at the prime specified in the task. Theorem 3 determines the minimum order of a finite-field plane for a full Freiman $2$-isomorphism up to a factor $1+o(1)$.

The same sets satisfy the prime-field class test on their **entire** input, and their largest Sidon subset has size $(1+o(1))\sqrt N$ (Theorem 4). The example distinguishes the information needed to reconstruct original differences from the information needed to extract a Sidon subset. The general implication from popular differences to a one-way map with many distinct values, or to dense rows, remains open. These are paper results with an exact finite checker. The comparison coefficient $c_0=2/(3\sqrt3)$ is from the October 2026 sidon-palomar report, the earliest proof in the available sources, and independently Park. [Middle-energy reduction, §§4–6](../lower-middle-energy/NOTES.md) · [October report, Theorem 1.1 and Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)

## 1. Counting pairs in a finite target

Let $A\subset\mathbb R$ have size $N>0$. Count signed, ordered differences, including zero. Put
$$
r_A(d)=\#\{(a,b)\in A^2:a-b=d\},\qquad E(A)=\sum_d r_A(d)^2.
$$
This equals the ordered additive energy since $a-b=c-d$ is equivalent to $a+d=c+b$. For $d>0$, $r_A(d)=r_A(-d)$ is also the multiplicity among unordered pairs with positive gap $d$. Let $H_A(m)$ be the sum of the $m$ largest multiplicities, padding by zeros. A map preserves sums if every source pair-sum equality gives a target equality, including when summands repeat. A Freiman $2$-isomorphism onto its image preserves equalities in both directions.

**Theorem 1.** Take $B\subseteq A$, any map $f:B\to G$ to a finite abelian group of order $M$, and any nonempty set $\mathcal Q\subseteq B^2$ of ordered pairs. Fix a nonnegative integer $L$. At each target difference store a list of at most $L$ predicted source differences. The number of pairs in $\mathcal Q$ for which the list at $f(a)-f(b)$ contains $a-b$ is at most
$$
                 H_A(LM)\ \le\ \sqrt{LM E(A)}.                         \tag{1}
$$
Among the ordered pairs of elements of $\mathcal Q$ whose **target** differences agree, the fraction whose **source** differences agree is at most
$$
                         \frac{M E(A)}{|\mathcal Q|^2}.                 \tag{2}
$$

**Proof.** All the lists together name at most $LM$ source differences. Their total multiplicity on $A^2$ gives the first inequality of (1), and Cauchy–Schwarz gives the second. Write $n_g$ for the number of pairs of $\mathcal Q$ with target difference $g$. There are $\sum_g n_g^2\ge|\mathcal Q|^2/M$ target coincidences. At most $E(A)$ of them are also source coincidences. The argument allows $\mathcal Q$ and the lists to be chosen after fixing the map. If a list predicts absolute differences, including both signs converts it to a list of at most $2L$ signed differences, so (1) applies with that budget.

For a Freiman $2$-isomorphism, $a-b$ and $f(a)-f(b)$ determine each other, by applying the two sum implications to $a+d=c+b$. In particular
$$
               M\ \ge\ |B-B|\ \ge\ |B|^4/E(A).                        \tag{3}
$$
If $E(A)=o(N^3)$, $M=O(N)$ and $|\mathcal Q|\ge\rho N^2$ for fixed $\rho>0$, (2) tends to zero. Even a bounded list recovers the source difference on only $o(|\mathcal Q|)$ pairs by (1). This applies if $\mathcal Q$ is the dense graph of popular differences. More precisely, for $0\le\delta\le1$, if differences of multiplicity at least $\Lambda>0$ carry at least $(1-\delta)N^2$ pairs, their set $\mathcal P$ satisfies
$$
             (1-\delta)^2 N^4/E(A)\ \le\ |\mathcal P|\ \le\ N^2/\Lambda .
$$
The lower bound uses Cauchy–Schwarz on those differences. The upper bound sums their multiplicities. Thus $\Lambda/\sqrt N\to\infty$ and $\delta\to0$ can place $|\mathcal P|$ strictly between the linear and $N^{3/2}$ scales. The accepted middle-energy estimate already excludes bounded doubling of a positive fraction of $A$ in its original coordinates. [Middle-energy note, Proposition 6](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

## 2. A family near the upper end of that range

**Theorem 2.** Let $t\ge2$ and $u\ge1$ be integers, $k=t^2$, $b=tu$ and $N=kb^2$. Let $q$ be the least prime at least $k$. With $c_i$ the least residue of $i^2\bmod q$, put
$$
 T=2b-1,\qquad U_i=2qi+c_i,\qquad
 A=\{T^2U_i+Ty+x:0\le i<k,\ 0\le x,y<b\}.
$$
As $t,u\to\infty$,
$$
\begin{aligned}
 D:=|A-A|&=(k(k-1)+1)T^2\ \sim\ 4kN=4N^{3/2}/u,\\
 E(A)&=(2k^2-k)\left((2b^3+b)/3\right)^2
           \ \sim\ (8/9)N^3/k=(8/9)uN^{5/2}.
\end{aligned}                                                         \tag{4}
$$
For $\mathcal P=\{d:r_A(d)\ge\sqrt{uN}\}$, we have $|\mathcal P|\sim D$, and $\mathcal P$ carries $(1-o(1))N^2$ pairs. In particular, for every fixed $K>0$, a $1-o(1)$ fraction of the unordered pairs have positive gap of multiplicity at least $K\sqrt N$. The set $\mathcal P$ lies in an ordinary integer interval of size $O(D)$ and satisfies
$$
       |\mathcal P+\mathcal P|\le(8+o(1))|\mathcal P|,\qquad
       |2\mathcal P-2\mathcal P|\le(16+o(1))|\mathcal P|.              \tag{5}
$$
For any choice in Theorem 1, the fraction of **all** $N^2$ ordered pairs successfully decoded in $\mathcal Q$ is at most
$$
                           \frac1k+\frac{LM}{kN}.                      \tag{6}
$$
In particular with one prediction per label, decoding a fixed positive fraction takes $\Omega(kN)$ labels. With $u=\lceil\log(t+1)\rceil$, this is $N^{3/2-o(1)}$, even though $D=o(N^{3/2})$. The same scale is necessary on any graph containing a fixed positive fraction of $A^2$, including all pairs of a positive-density restriction.

**Proof.** Each coordinate of an offset sum lies in $[0,T)$. Therefore equality of integer sums means equality of offset sums in each coordinate and equality of sums of two $U_i$. These row labels form a subset of the Erdős–Turán Sidon construction. Since $c_i+c_j<2q$, equality of two label sums determines $i+j$ and $c_i+c_j$. Modulo the odd prime $q$, the sum and sum of squares determine the product and hence the unordered pair of roots. Each $i<q$, so the two row indices agree as an unordered pair, also for repeated rows. Conversely these conditions imply equality in $A$. The representation of a single point is unique, so $|A|=N$. [Accepted Erdős–Turán construction](../../../ErdosSwarm/Erdos30.lean#L299)

In particular each nonzero difference $e$ of row labels determines one ordered pair of rows, and $e=0$ accounts for $k$ row pairs. For $|v|,|w|<b$ the difference $T^2e+Tv+w$ has exactly
$$
              m(e)(b-|v|)(b-|w|),\qquad m(0)=k,\quad m(e)=1\ (e\ne0) \tag{7}
$$
representations. Indeed $Tv+w$ fills the centered interval of $T^2$ integers exactly once. Different $e$ give disjoint such intervals. Summing the support and the squared multiplicities proves (4), using $\sum_{|v|<b}(b-|v|)^2=(2b^3+b)/3$. In particular $E(A)/N^{5/2}\to\infty$ and $E(A)/N^3\to0$.

The pairs missing $\mathcal P$ number at most $\sqrt{uN}\,D=O(N^2/\sqrt u)$. For every row gap take all $|v|,|w|\le b-\lceil b/u^{1/4}\rceil$. Their multiplicities are at least $b^2/\sqrt u=\sqrt{uN}$, and they account for a $1-o(1)$ fraction of the offset gaps. This proves $|\mathcal P|\sim D$. The integer model lies in $[0,H)$ for $H=2qkT^2$, since $U_i<2qk$ and the offsets are below $T^2$. The prime number theorem gives $q\sim k$, whence $H\sim8kN\sim2D$. The intervals containing $\mathcal P+\mathcal P$ and $2\mathcal P-2\mathcal P$ have at most $4H$ and $8H$ integers, proving (5). We use only the consequence of the prime number theorem that the nearest primes above and below $x$ are $(1+o(1))x$. [Park, prime choice in the lower bound](https://doi.org/10.5281/zenodo.24528338)

Pairs in the same row account for $kb^4=N^2/k$ pairs. Each gap of a pair in different rows occurs at most $b^2$ times by (7). Thus all the $LM$ predictions together can recover at most $N^2/k+LMb^2$ pairs, proving (6). If $|\mathcal Q|\ge\rho N^2$, divide (6) by $\rho$ for the success fraction within $\mathcal Q$. In particular, an argument through Balog–Szemerédi–Gowers or a Bogolyubov difference set that aims to reflect equalities in a group of order $O(N)$ encounters this obstruction **even with** (5) and the explicit containing interval already in hand.

**Proposition 2a (sharp recovery at the prescribed prime scale).** Suppose $p^2/N\to c\in(0,1)$ for primes $p$, and fix an integer $L\ge1$. Over all sum-preserving maps $A\to\mathbb F_p^2$ and lists of at most $L$ predictions per target difference, the maximum fraction of $A^2$ recovered is
$$
                         (1+cL+o(1))/k .
$$
The same asymptotic holds with the map required to be onto and with credit given only for pairs having gaps in $\mathcal P$. At $p\sim\sqrt{3N/4}$ the best single prediction per target difference recovers $(7/4+o(1))/k$ of all pairs.

**Proof.** Inequality (6) gives the upper bound. Place the row indexed by $i$ at $v_i+[0,b)^2$ in $G=\mathbb F_p^2$, sending $(i,x,y)$ to $v_i+(x,y)$. Every choice of origins preserves sums by the row-pair property. Use $\lceil p/b\rceil^2=(c+o(1))k$ rows with origins $(jb,\ell b)$ for $0\le j,\ell<\lceil p/b\rceil$ to cover the whole plane. Split the remaining rows into two parts $I,J$ of sizes differing by at most one, and choose their origins independently and uniformly in $G$.

Set $h=\lfloor b/\sqrt t\rfloor$, $W=[-h,h]^2\cap\mathbb Z^2$ and $M=p^2$. Eventually $p>2b$, so offsets in $W$ stay distinct in $G$. For each $g\in G$, let $X_g$ count $(i,j)\in I\times J$ with $g-(v_i-v_j)\in W$. These indicators are pairwise independent. If two pairs share an origin, condition on that origin. The other origins remain independent uniform, and each success probability stays $|W|/M$. Disjoint pairs are independent directly. Hence
$$
 \mu=\mathbb E X_g=|I||J|(2h+1)^2/M\asymp\sqrt k,\qquad
 \operatorname{Var}(X_g)=\mu(1-|W|/M).
$$
For $\mu>L-1$, Chebyshev gives $\Pr(X_g<L)\le\mu/(\mu-L+1)^2=o(1)$. Averaging over $g$, some choice of origins has only $o(M)$ such bins.

Reserve the $T^2=o(M)$ bins for the distinct within-row offset differences and predict their true integer differences there. This recovers all $N^2/k$ within-row pairs. In every remaining bin with $X_g\ge L$, choose $L$ of its ordered row pairs. Each supplies its own true gap, since the row pairs are distinct and $I,J$ are disjoint. Its offset in $W$ gives at least $(b-h)^2$ representations at that very bin by (7). These bins recover at least $(M-o(M))L(b-h)^2$ more pairs. This meets (6) to the stated order. All the selected cross-row gaps lie in $\mathcal P$ eventually since $(b-h)^2\sim b^2$ and $\sqrt{uN}=b^2/\sqrt u$. Within rows, the loss from discarding gaps outside $\mathcal P$ is at most $T^2\sqrt{uN}=o(N^2/k)$. This proves the version counting only popular pairs.

**The fraction recoverable from a given list of true gaps.** For fixed $0<z<1$ let
$$
 \lambda(z)=1-z+z\log z,\qquad \theta(z)=1-z^2+2z^2\log z.
$$
Then $H_A(\lfloor\lambda(z)D\rfloor)/N^2\to\theta(z)$. To see this, take the cross-row gaps with $(b-|v|)(b-|w|)\ge zb^2$. In the uniform count of offset differences, each normalized height $(b-|v|)/b$ tends to the uniform distribution on $[0,1]$. The two-coordinate counts are Riemann sums. The area where $xy\ge z$ in the unit square is $\int_z^1(1-z/x)\,dx=\lambda(z)$. Weighting by pair multiplicity gives $4\int_z^1 x\int_{z/x}^1 y\,dy\,dx=\theta(z)$, since the mean of $xy$ is $1/4$. This choice takes the largest cross-row multiplicities. The same-row gaps have total pair mass $1/k$ after normalization, and adjusting $o(D)$ cross-row gaps changes the normalized mass by at most $o(D)b^2/N^2=o(1)$. At $z=1/2$, between $15.34\%$ and $15.35\%$ of all gap labels suffice for between $40.34\%$ and $40.35\%$ of the pairs. This optimum counts a list of true differences directly. The next construction realizes the full list by a map on points.

## 3. An asymptotically smallest plane preserving both implications

**Theorem 3.** For the set in Theorem 2 let $Q$ be the least prime at least $2bq$. The map
$$
 (i,x,y)\longmapsto
 \left(\left\lfloor Qi/q\right\rfloor+x,\quad
       \left\lfloor Qc_i/q\right\rfloor+y\right)\pmod Q                \tag{8}
$$
is a Freiman $2$-isomorphism into $\mathbb F_Q^2$. Consequently the smallest prime-field plane admitting such a model has order $(1+o(1))D$. The same asymptotic holds for the minimum over all finite abelian targets.

**Proof.** True source sums have matching unordered row pairs and matching offset sums, so (8) preserves them. Conversely suppose two target sums agree. In either coordinate write $z_1,\ldots,z_4$ for its four label coordinates in $[0,q)$ and take signs $+,+,-,-$. The signed sum of the rounded entries and the offsets equals $mQ$ for some integer $m$. The signed sum of the four rounding errors has absolute value strictly less than two. The signed sum of the offsets has absolute value at most $2b-2$. Hence
$$
 \frac Qq\,|z_1+z_2-z_3-z_4-mq|<2b.
$$
Since $Q/q\ge2b$, the integer inside the absolute value vanishes. Applying this in both coordinates yields equality of the two label sums on the parabola over $\mathbb F_q$. Its Sidon property gives the same unordered rows. Cancelling their rounded entries leaves equal offset sums modulo $Q$, hence equal integer sums since $2b-2<Q$. This proves the reverse implication. It also gives injectivity by cancelling a common summand in the source.

Every faithful target has at least $D$ elements by (3). The primes satisfy $Q\sim2bq$ and $q\sim k$, so $Q^2\sim4b^2k^2\sim D$. In particular the order of labels required in (6) is sufficient even for recovering **every** difference with a single prediction.

## 4. A one-way plane map at the Sidon scale

**Theorem 4.** Write $s(A)$ for the largest Sidon subset size, with repeated summands allowed. At every prime $p\ge\max(t,b)$ the class count in the accepted prime-field test satisfies $d_p(A)=N$. For all odd primes $p\le tb$ there is a restriction of size $p^2$ with a bijective sum-preserving map onto $\mathbb F_p^2$. Each of its $p$ vertical parabola translates lifts to $p$ Sidon points. On this family $s(A)/\sqrt N\to1$. [Class-count test and parabola extraction, §4](../lower-middle-energy/NOTES.md#4-a-test-for-general-inputs-over-a-prime-field)

**Proof.** Write $i=at+c$ with $0\le a,c<t$. The vector $(a,c,x,y)$ preserves equal sums since the unordered row pair and the two offset sums are determined in $A$. These vectors are distinct modulo every $p\ge\max(t,b)$. Every vector-valued sum-preserving map factors through the universal $\mathbb F_p$ symbol space defining $d_p(A)$, giving the claimed $N$ distinct classes. This is the box criterion of the October report. It applies to every $p\sim\sqrt{3N/4}$ and gives the full class count at the prime specified in the task. [October report, box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L820)

The two integer coordinates $(ab+x,cb+y)$ map $A$ bijectively and sum-preservingly onto $[0,tb)^2\cap\mathbb Z^2$. Keep the square $[0,p)^2$ and reduce both coordinates modulo $p$. Its restriction $B$ has $p^2$ distinct images. The parabola is Sidon by the sum and sum-of-squares argument, as are all its translates, and the selected representatives inherit this property. The target has $p^6$ ordered difference coincidences, of which exactly $E(B)$ are genuine. Cauchy–Schwarz on $B-B\subseteq A-A$ gives $p^8/D\le E(B)\le E(A)$. At $p\sim\sqrt{3N/4}$ the genuine fraction is therefore $\Theta(1/k)$ by (4), while the restriction supplies a Sidon set of size $p$. Taking a prime $p\sim tb$ from below gives $s(A)\ge(1-o(1))\sqrt N$. The use of only the forward sum implication for Sidon pullback also appears in Bailleul–Riblet's compression argument. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181)

For the matching upper bound let $s_i$ count a Sidon set in row $i$ and $s=\sum_i s_i$. Every nonzero within-row offset difference can occur in at most one ordered pair across all rows. Thus $\sum_i s_i(s_i-1)\le T^2-1$ and $s^2\le ks+k(T^2-1)$. In particular $s\le k+\sqrt k\,T=O(\sqrt N)$.

Shift the chosen offsets in each row by every vector in $[0,w)^2\cap\mathbb Z^2$, with integer $w\ge1$. The resulting counts across all rows and sites sum to $sw^2$. Their sum of squares is at most $sw^2+w^4-w^2$. The diagonal contributes $sw^2$. Each ordered pair of distinct shift vectors determines a nonzero within-row difference, so contributes at most once across the rows. There are at most $k(b+w-1)^2$ row and site choices. Cauchy–Schwarz gives
$$
                   s^2\le k(b+w-1)^2\bigl(1+(s-1)/w^2\bigr).
$$
Take $w=\lceil t u^{3/4}\rceil$. Then $w/b\to0$ and $s/w^2=O(u^{-1/2})$. This gives $s\le(1+o(1))\sqrt N$. The argument extends the accepted one-dimensional row window count to square windows. [Middle-energy note, Theorem 1](../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family) · [Phal–Gemini, sliding-window estimate](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Exact checks

Run the standard-library checker from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-popular-gaps/check.py
~~~

It enumerates 35,770 choices of a finite map and a nonempty selected pair graph for (1)–(2), including optimal lists of lengths one and two. For Proposition 2a it verifies the mean and variance on 397,186 outcomes, constructs lists for 12 surjective map/list choices and compares their actual scores with the bounds. It compares 40 signed-gap histograms with (7), counts energy independently from integer sums, checks both directions of (8) on 140,228 unordered pairs including diagonals, and checks the square-window inequality at three widths on 14,059 Sidon subsets. For the $29^2$-point section of the $t=4$, $b=8$ host it counts 33,048,073 genuine coincidences among 594,823,321 plane coincidences and checks all 29 lifted Sidon sets. [Checker](check.py)

At $t=32$, $b=32768$, $N=2^{40}$, summing the exact histogram by offset height shows that over $99\%$ of ordered pairs have multiplicity at least $32\sqrt N$. The interval bounds give $|\mathcal P+\mathcal P|<10|\mathcal P|$ and $|2\mathcal P-2\mathcal P|<20|\mathcal P|$. For $p=908101$, (6) limits a single guess per plane difference to less than $1/580$ of the pairs and (2) limits the genuine fraction of all plane coincidences to less than $1/1500$ on $A^2$. The rounded construction with $q=1031$, $Q=67567627$ satisfies
$$
 D=4{,}499{,}068{,}572{,}007{,}425
 \ \le\ Q^2=4{,}565{,}384{,}218{,}411{,}129\ <\ 1.02D .
$$
At $t=10000$, $b=100000$, $N=10^{18}$ and $p=866025437$, the finite Chebyshev estimate in Proposition 2a places $k$ times the optimal single-guess fraction strictly between $1.73$ and $1.7501$. The large instances use integer counts and rational comparisons. The limiting percentages at $z=1/2$ use rational bounds on $\log 2$. Literature comparison was limited to the available offline sources.
