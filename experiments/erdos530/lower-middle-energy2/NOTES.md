# Popular differences can defeat both the prime and the row tests

**Paper result for Erdős #530.** There are explicit sets $A$ of $N$ integers on which all but a vanishing fraction of pairs have differences of multiplicity greater than $N^{5/8}$. Even after arbitrary deletions and rebuilding all pair-sum relations, neither of the two sufficient conditions at the end of the [middle-energy note](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove) holds with any fixed positive margin. Nevertheless
$$
                           s(A)=(1+o(1))\sqrt N.
$$
The successful map is reduction modulo $N$. It has a cyclic target containing a Sidon set of the required size. The obstruction concerns the inference from popularity to those two conditions. A universal improvement over $c_0=2/(3\sqrt3)$ remains open.

## 1. Construction and statements

Use $[m]=\{0,\dots,m-1\}$. Let $t$ tend to infinity through primes. Put $k=t^{2t}$, $H=tk$, and take the **least prime** $q>k^2$ congruent to $1+k\bmod H$. This class is a unit, so Dirichlet's theorem applies. Set
$$
 N=q(q-1),\qquad L=N/k,\qquad M=tN=HL .
$$
In particular $t\nmid L$ and $L/k\to\infty$. For $i\in[k]$ write its base-$t$ digits from the low end as $a_0,b_0,\ldots,a_{t-1},b_{t-1}$. Define
$$
 u_i=\left(\sum_{\nu=0}^{t-1}a_\nu b_\nu\right)\bmod t,\qquad
 R=\{i+ku_i:i\in[k]\},\qquad A=R+H[L]\subset[M].                 \tag{1}
$$

A map preserves sums if equal sums of two inputs, allowing repeats, give equal sums of outputs. A Sidon subset has all its unordered pair sums distinct, including doubles. Let $s$ denote its maximum size. Write $E$ for the number of ordered equalities of two pair sums and $r_d$ for the number of pairs of positive gap $d$.

**Theorem.** The following hold for (1). Equations cited by number below are local unless explicitly attributed to the earlier note.

1. $N^3/(2t)\le E(A)\le (1/t+1/\sqrt k)N^3$. For every fixed $K$, the fraction of pairs with $r_d\le K\sqrt N$ tends to zero. The combined estimate (9) in the middle-energy note, even with its optimizations, has limiting coefficient $c_0$.
2. For every prime sequence $p\to\infty$ with $p=o(L)$,
   $$
   \max_{B\subseteq A} d_p(B) \le (1/2+o(1))N.                       \tag{2}
   $$
   Here $d_p$ counts distinct symbols in the $\mathbb F_p$-space modulo **all** pair-sum relations on $B$, as in [§4](../lower-middle-energy/NOTES.md#4-a-test-for-general-inputs-over-a-prime-field). This includes $p\sim\sqrt{3N/4}$.
3. Suppose $B\subseteq A$ admits an injective sum-preserving map to $X\times[J]$, with $X\subset\mathbb R$, $|X|=b$, $b^2=O(N)$ and $J=O(N)$. Then
   $$
                            |B|\le(1/2+o(1))N.                      \tag{3}
   $$
   In particular, with $\alpha=|B|/N$ and $\sigma=|B|/(bJ)$, no row model in the earlier [equation (4)](../lower-middle-energy/NOTES.md#2-projection-of-rows-with-arbitrary-labels) has $\alpha\sigma\ge1/2+\epsilon$ for fixed $\epsilon>0$ along a subsequence. Indeed that would require $\alpha\ge1/2+\epsilon$, $bJ\le 2N$ and $b=o(J)$ by the long-row hypotheses there.
4. $q-1\le s(A)\le \sqrt N+k/2+\sqrt{k\sqrt N+k^2/4}$.

The $k$ physical progressions in (1) need only cover $A$ for the upper bound in part 4. Giving them separate row and offset coordinates would require respecting carries to apply the earlier (4). Statement (3) rules out even choosing different coordinates. It does not address arbitrary cyclic models, or all the tests in the later [synthesis](../lower-synthesis/NOTES.md).

### The cyclic lift

Modulo $N=kL$, the $L$ points of progression $i$ have quotients $u_i+tj\bmod L$ after subtracting $i$ and dividing by $k$. These run through every class because $\gcd(t,L)=1$. Thus reduction is bijective. In $\mathbb Z/(q-1)\times\mathbb F_q$ take $(h,g^h)$ for a generator $g$ of $\mathbb F_q^\times$. A pair sum determines the sum and product of the two field entries, hence their unordered pair and both indices up to order. By CRT this gives $q-1$ Sidon points modulo $N$ and unique preimages in $A$. This is the Ruzsa construction used by [Park](https://doi.org/10.5281/zenodo.24528338) and the forward implication of [Bailleul–Riblet](https://arxiv.org/abs/2605.03181). The upper bound is the [common-step window bound, Theorem 1](../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family), applied with step $H$. Since $k=o(\sqrt N)$ this proves the asymptotic.

### Fourier estimate and energy

Put $e(z)=\exp(2\pi iz)$. At each nonzero frequency $h\bmod H$,
$$
                 \left|\frac1k\sum_{r\in R} e(hr/H)\right|\le k^{-1/4}.       \tag{4}
$$
If $t\mid h$, the sum vanishes by summing over $i$. Otherwise the normalized sum factors over digit pairs. Each factor is $t^{-2}\sum_{a,b\in[t]}z_a w_b e(hab/t)$ with $|z_a|=|w_b|=1$ from the linear terms. The rows of the character matrix are orthogonal of squared norm $t$. Cauchy–Schwarz bounds the factor by $t^{-1/2}$, giving (4).

Over $\mathbb Z/M$, the normalized character sum of $A$ vanishes off multiples of $L$ and on them reduces to that of $R$. Hence $E(A)$ is at most the cyclic energy. By character orthogonality and Parseval,
$$
 E(A)\le \frac1M\sum_{h\bmod M}\left|\sum_{a\in A}e(ha/M)\right|^4\le \frac{N^4}{M}+\left(Nk^{-1/4}\right)^2 N
 = (1/t+1/\sqrt k)N^3.
$$
Here we used Parseval on the nonzero frequencies. The lower bound follows from $|A-A|\le2M$ by Cauchy–Schwarz. Thus $E(A)=o(N^3)$ and $E(A)/N^{5/2}\to\infty$. At most $MK\sqrt N$ pairs have positive gap of multiplicity at most $K\sqrt N$, so even $K=N^{1/8}$ works. Since $|A-A|=o(N^{3/2})$, [Proposition 6 and the exact limit following it](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove) apply. In particular the light pairs give $o(N^2)$ weighted mass, and the other gaps give at most one template size apiece in the earlier (9). This also explains why the [two-representative bound](../lower-low-energy/differences.md#a-finite-bound-from-the-difference-multiplicities) gives no fixed gain here. Its lift uses [sidon-palomar, Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1275-L1335).

## 2. A sumset bound for parallel lines

Let $S\subset\mathbb Z\times V$ be finite nonempty, with $V$ a real vector space or an $\mathbb F_p$-space. For $v\in V$ project $(x,y)$ to $y-xv$. Write $r$ for the number of occupied fibres and $h$ for the largest fibre size. In the finite-field case assume $2r-1\le p$. Then
$$
                   |S+S|\ge\max\{rh,\ 4|S|-2h-2r+1\}.              \tag{5}
$$
The largest fibre added to each fibre gives $r$ distinct fibres each with at least $h$ points. For the other bound let $P_j$ be the labels of fibres with at least $j$ points. Each label of $P_j+P_j$ has at least $2j-1$ sums, by integer addition in the first coordinate. There are at least $2|P_j|-1$ such labels by ordering in the real case, or by [Cauchy–Davenport with minimum subgroup order](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/CauchyDavenport.lean#L116) in the other case. Count layer one, then layers $2j-2,2j-1$ for $2\le j\le h$. The sum is at least
$$
 (2r-1)+2\sum_{j=2}^h(2|P_j|-1)=4|S|-2h-2r+1.
$$

We use the classical finite Szemerédi theorem in the form that a subset of an interval of density at least $1/3$ contains a positive-step progression of any fixed length $s\ge3$ once the interval is sufficiently long. The step can be bounded in terms of $s$ alone at density at least $1/2$, by splitting into sufficiently long fixed blocks and discarding the last incomplete block. If the graph above this progression satisfies the midpoint relations on consecutive triples, the graph points have a constant successive increment. Thus a choice of $v$ gives $h\ge s$, dividing the increment by the step (which must be nonzero modulo $p$ in that case).

### Proof of the prime obstruction

It suffices to bound any subset with an injective sum-preserving map into an arbitrary $\mathbb F_p$-space. Indeed choose one representative of each distinct symbol on $B$ and restrict the quotient map to those representatives.

Fix an integer $C\ge2$. Cut each progression in (1) into blocks of $m=Cp$ consecutive offsets and a remainder. On a block with at least half its sites retained, take $S$ to be the graph of the map over these offsets. We have $|S+S|\le2m-1$ since its second-coordinate sums are determined by its first-coordinate sums. Take $s>4C$ fixed. For sufficiently large $p$ the progression just obtained has step less than $p$, so $h\ge s$ for a suitable $v$. The first bound in (5), which needs no hypothesis on $r$, gives $r\le2m/s<p/2$. Injectivity gives $h\le p$, since a line has at most $p$ possible second coordinates. The other bound in (5) yields
$$
                  |S|/m\le 1/2+1/(2C)+1/s.
$$
This also bounds smaller restrictions. Remainders cost at most $Cp/L$ of all points. Take $p\to\infty$ first, then $C\to\infty$ with $s>4C$. This proves (2) without any information on cross-progression relations.

## 3. Extending a graph from the sparse set

Here is the main step for (3). Suppose to the contrary that $|B|\ge(1/2+\epsilon)N$ along a subsequence, $0<\epsilon<1/2$. Write $F\subset[M]\times\mathbb R^2$ for the graph of the proposed map $f=(x,j)$ on $B$. In particular $|F|=|B|$. Both
$$
                             C_+=F+F,\qquad C_-=F-F
$$
are graphs over the first coordinate, by preservation of sums and rearrangement. Each has at most $2M$ elements.

For any nonempty graph $U$ over a subset of $[M]$, define a score at $d=(a,y)$, $a\in[M]$, by
$$
 w_U(d)=\frac{1}{2|U|}\sum_{z\in U}
              \left(1_{C_+}(d+z)+1_{C_-}(d-z)\right).                 \tag{6}
$$
At each $a$, the scores summed over $y$ are at most one. Thus a threshold above $1/2$ picks a graph. We first compare scores on $A$ with scores on $[M]$.

**Sampling lemma.** Let $W$ be a product of a fixed positive number $n$ of such scores, with repetitions allowed, where every $|U|\ge N/2$. Put $P(a)=\sum_y W(a,y)$. Uniformly over these choices,
$$
                    \frac1N\sum_{a\in A}P(a)
                 =  \frac1M\sum_{a\in[M]}P(a)+o(1).                  \tag{7}
$$

*Proof.* On the first coordinate use $G=\mathbb Z/(4M)$. This keeps all comparisons in (6) exact on $[M]$. On the label coordinate use a finite abelian group $Y$ preserving all needed equalities and inequalities. Indeed all candidate labels for a positive score on $G$ belong to the finite list of label differences $C_+-U$ or sums $C_-+U$ (take the union over factors). Take rational coordinates on the span of all initial labels, clear denominators, then reduce modulo a sufficiently large integer to preserve distinctness on this list and on all initial labels. Every candidate in the finite group still comes from the list. This argument allows $Y$ to depend on all the graphs.

Use Fourier coefficients normalized by group size. For one term of (6) averaged over $U$, the absolute coefficient at $(\xi,\eta)$ is
$$
 \frac{|G||Y|}{|U|}\,|\widehat{1_{C_\pm}}(\xi,\eta)|\,
                             |\widehat{1_U}(\xi,\eta)|.
$$
By Cauchy–Schwarz and Parseval the sum over both frequencies is at most $\sqrt{|C_\pm|/|U|}\le 2\sqrt t$. For each fixed $\eta$, the sum over $\xi$ alone is at most $2\sqrt t/|Y|$. Indeed for any graph $V$,
$$
 \sum_{\xi}|\widehat{1_V}(\xi,\eta)|^2=|V|/(|G||Y|^2),
$$
by first weighting each occupied site by its label character of absolute value one. Both bounds hold for the average $w_U$. Multiplying the scores convolves their transforms. For a fixed label frequency, use the slice bound for one factor and the full bounds for the others, giving $(2\sqrt t)^n/|Y|$. Summing $W$ over labels takes the zero slice times $|Y|$. Hence the function $P$ extended by the same formula to $G$ has Fourier coefficients of absolute sum at most $(2\sqrt t)^n$.

To see the needed discrepancy for **every** character on $G$, write $\nu(a)=t1_A(a)-1$ on $[M]$ and extend it periodically with period $H$. On $\mathbb Z/H$ its constant coefficient vanishes and every other coefficient has magnitude at most $k^{-1/4}$ by (4). For any real $\theta$,
$$
 \left|\frac1M\sum_{a\in[M]}\nu(a)e(a\theta)\right|
 \le k^{-1/4}\left(1+\frac HM\sum_{i=1}^{H-1}\frac1i\right).           \tag{8}
$$
In fact the normalized geometric sum at frequency $\beta$ is bounded by $\min(1,1/(2M\|\beta\|))$, taking one at integral $\beta$, with $\|\cdot\|$ distance to the nearest integer. Order the $H$ frequencies $\theta+h/H$ by this distance. The $(i+1)$st distance is at least $i/(2H)$ by spacing. This proves (8), including when the nearest frequency is a tie. Multiplying by $(2\sqrt t)^n$ still gives $o(1)$ because $k=t^{2t}$. Fourier expansion proves (7).

**Two applications of the scores.** Fix $0<\delta<1/8$ and define
$$
 U=\{d:w_F(d)>1-\delta^2\},\qquad
 D=\{d\in U:w_U(d)>1-\delta\}.
$$
These are graphs, and $F\subseteq U$ since $w_F=1$ on $F$. The two tests in (6) are symmetric in the tested points (use $C_-=-C_-$). Thus
$$
                   \sum_{d\in F}(1-w_U(d))\le\delta^2|F|.
$$
Apply (7) with different powers for the two thresholds. Take $W=w_F^{m_1} w_U^{m_2}$ with $m_1=\lceil\delta^{-3}\rceil$, $m_2=\lceil\delta^{-3/2}\rceil$. Its sum on $F$ is at least $(1-m_2\delta^2)|F|$ by Bernoulli's inequality. Above each site the mass outside $D$ is at most
$$
                 (1-\delta^2)^{m_1-1}+(1-\delta)^{m_2-1}
$$
by keeping one factor of the score failing its threshold and summing that score. Consequently
$$
 \frac{|D|}M\ge (1-m_2\delta^2)\frac{|B|}N
             -(1-\delta^2)^{m_1-1}-(1-\delta)^{m_2-1}-o_\delta(1).   \tag{9}
$$
We can take $\delta\to0$ sufficiently slowly that $|U|\ge |D|\ge(1/2+\epsilon/2)M$. Equivalently, for each successive fixed $\delta\downarrow0$ choose a sufficiently large member of the alleged counterexample subsequence. At most $2\delta M^2$ ordered pairs in $D^2$ have sum outside $C_+$, because $D\subseteq U$ and $w_U>1-\delta$ on $D$.

### Removing exceptional pairs

We claim there is $S\subseteq D$ with
$$
 |D\setminus S|=o(M),\qquad |S+S|\le2M+o(M),
 \qquad\text{every consecutive three-term progression of sites in }S
 \text{ lifts to a progression}.                                      \tag{10}
$$
Here the last assertion means any three sites $a,a+d,a+2d$ in the domain, $d>0$.

Choose a maximal collection of ordered pairs $(d,e)\in D^2$ with $d+e\notin C_+$, having distinct first entries, distinct second entries and distinct sums across the collection. For each pair use all $u\in U$ with $d-u\in C_-$ and $e+u\in C_+$. There are at least $(1-4\delta)|U|$ such $u$. In three tagged parts $C_-, U, C_+$ insert the triangles
$$
                              (d-u,\ u,\ e+u).
$$
These triangles are edge-disjoint. The first edge determines $d$, the second determines $e$, and the outside edge determines $d+e$. Each determines the chosen pair and then $u$. Every triangle of the resulting graph has vertices $(x,u,z)$ with $x+u,z-u\in D$ and $x+z\notin C_+$. Thus there are at most $2\delta M^2|U|$ triangles in all. On at most $5M$ vertices the [triangle removal lemma](../lower-small-doubling/NOTES.md#2-counting-progressions-when-the-sumset-is-small) implies that the collection has size $o(M)$.

Remove its first and second entries from $D$. By maximality the only sums outside $C_+$ that can remain are among the selected sums. Also delete each point whose doubled first coordinate is the first coordinate of a selected sum. This costs at most one more deletion per selected pair. For any three remaining sites in progression, the two sums at the doubled middle site are now in $C_+$ and agree since it is a graph. This proves (10).

### Proof of the row obstruction

Every affine line of the form $y=y_0+av$ meets $D$ in $o(M)$ points, uniformly in $v\in\mathbb R^2$.

* If the offset component of $v$ is nonzero, the offsets on the line are distinct. Each belongs to $[J]+[J]-[J]$ by a successful sum comparison with $F$, giving at most $3J=O(N)$ possibilities.
* If the row component is nonzero, the row labels on the line are distinct. For each fixed $z\in F$, at most $b^2$ points on the line have $d+z\in C_+$ since its row label lies in $X+X$. Each $d\in D$ succeeds for at least $(1-2\delta^2)|F|$ choices of $z$. This bounds the count by $b^2/(1-2\delta^2)=O(N)$.
* For $v=0$, all successful sums $d+z$ with $d$ on the line and $z\in F$ are distinct as **pairs** $(d,z)$ vary. Equality forces equal labels of $z$, then equal $z$ by injectivity, and then equal $d$. The count on the line is at most $2M/((1-2\delta^2)|F|)=O(t)$.

All these bounds are $o(M)$. Apply §2 to $S$ from (10). It contains lifted progressions of arbitrarily large fixed length by Szemerédi and the midpoint property, since $|S|\ge(1/2+\epsilon/3)M$ eventually. Choose a direction maximizing $h$. Then $h\to\infty$ and $h=o(M)$, so $r\le |S+S|/h=o(M)$. Now (5) gives $|S+S|\ge4|S|-o(M)\ge(2+\epsilon)M$ eventually, contradicting (10). This proves (3).

## 4. Checks and scope

Run from the repository root

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/check.py
~~~

The [exact checker](check.py) imports the accepted middle-energy routines for primality, Ruzsa sets, Sidon testing, additive energy and subset enumeration. At $t=2$ it verifies the least admissible prime $337$, the bijection on all $113232$ points, all pair sums of the lifted witness, the window upper bound $418$ and the energy $533083723737012$ by triangular gap counts. On a smaller control with one digit pair and $q=5$ it also enumerates the maximum, seven. The control relaxes the digit count and prime-size requirement.

Other finite checks include character orthogonality, cyclic energies of the masks, the layers of (5) in 12,276 cases, the two scores and triangle argument on 730 graphs, and 64 examples of the Fourier calculation in the ring of eighth cyclotomic integers. For the threshold constants, taking $\delta=i^{-2}$ gives $m_1=i^6$, $m_2=i^3$, and each of the three losses $m_2\delta^2,(1-\delta^2)^{m_1-1},(1-\delta)^{m_2-1}$ is at most $1/i$ for $i\ge3$ by $(1-x)^r\le1/(1+rx)$. The computations test the identities on finite examples. The asymptotic arguments are paper proofs.

The earliest full proof of the universal coefficient located in the supplied sources is [sidon-palomar, 3 October 2026, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89). See also its §7 for the separation criterion and §8 for rigidity under deletions. [Park](https://doi.org/10.5281/zenodo.24528338) gives an independent proof. The [Phal–Gemini upper bound](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) concerns the minimum over inputs, whereas (1) has coefficient one. Other standard inputs here include [Dirichlet's theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L60) and Szemerédi's theorem on arithmetic progressions. A wider literature and priority check was unavailable offline. No new Lean result is claimed.
