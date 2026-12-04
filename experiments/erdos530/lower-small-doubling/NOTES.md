# A Sidon gain for every fixed doubling constant

For a finite real set $A$, write $s(A)$ for the largest size of a subset in which equal pair sums have equal unordered pairs of summands. Repeated summands are allowed. Put $N=|A|$ and $c_0=2/(3\sqrt3)$.

**Theorem 1.** For each fixed $K\ge1$ there is an explicit rational $\kappa_K>0$ such that, for every sufficiently large $N$,

$$
 |A+A|\le KN \quad\Longrightarrow\quad
 s(A)\ge (c_0+\kappa_K)\sqrt N .
$$

One choice is $\kappa_K=C^3 T(1/C^2)/12$, where $C=\lceil 1+K+K^2\rceil$ and $T$ is the triangle removal bound specified below. The threshold in $N$ is uniform over $A$. A much larger numerical bound holds for $|A+A|<(5N-3)/2$. Every sufficiently large set in that range has $s(A)\ge(4/5)\sqrt N$. On the wider range $|A+A|\le 3N-4$, Proposition 4′ gives $s(A)\ge(1/\sqrt2-o(1))\sqrt N$.

The October 2026 sidon-palomar report and Park's independent November proof give the coefficient $c_0$ for every input. Theorem 5.3 of the report already gives (1) at window fraction $1/2$ after cyclic extraction, and gives (2) for $0\le\rho\le1/4$, the full feasible range when each progression is counted once. Sections 2–3 below use triangle removal to supply the required progression density whenever $E(A)\ge\eta N^3$ for fixed $\eta>0$, including $|A+A|\le KN$ for fixed $K$. Section 4 derives the coefficient $1/\sqrt2$ throughout Freiman's $3k-4$ range and $1/\sqrt{K-1}$ for fixed $2\le K<3$, up to vanishing errors. These deductions are paper proofs. The computations at the end check finite counts and constants. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Theorem 5.3](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L470-L544) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)

## 1. A finite improvement from three-term progressions

Let $P(A)$ count triples $a<b<c$ in $A$ with $a+c=2b$, once per pair of endpoints. For an integer $m\ge1$, if $B$ is a Sidon subset of $\mathbb Z/m\mathbb Z$ of size $b$, then

$$
 \boxed{\displaystyle
 s(A)\ \ge\ \frac bm\left(\frac N2-
        \frac{N(N-1)-P(A)}{8m}\right)} \tag{1}
$$

To reduce to integers, choose a rational linear functional on the rational span of $A$ that is injective on $A\cup(A+A)$. Each forbidden coincidence excludes a proper hyperplane, and a finite union of proper hyperplanes cannot cover a vector space over $\mathbb Q$. Clear denominators. The resulting integer model preserves and reflects pair-sum equalities, so it preserves $s(A)$, $P(A)$, and $|A+A|$. In particular, the two ends of an arithmetic progression remain its ends, possibly in reverse order. This is Park's integer-model reduction. Bailleul and Riblet give another transfer from the reals. [Park, §2](https://doi.org/10.5281/zenodo.24528338) · [Bailleul and Riblet, §2](https://arxiv.org/abs/2605.03181)

For the integer model use independent uniform $\theta,\phi\in\mathbb R/\mathbb Z$. Retain $x$ with label $j$ when $z_x=x\theta+\phi\pmod 1$ lies in $J_j=[j/m,j/m+h)$, where $0\le j<m$ and $h=1/(2m)$. For each retained $x$, write $mz_x=j+e_x$ with $0\le e_x<1/2$, using representatives in $[0,1)$. An input pair-sum equality makes the difference of the two sums of $mz_x$'s an integer multiple of $m$. The corresponding difference of errors is an integer strictly between $-1$ and $1$, hence zero. Thus the labels preserve pair-sum equalities modulo $m$. Picking one input per occupied label in a translate of $B$ gives a Sidon set. Averaging the translate shows that $s(A)\ge(b/m)\mathbb E H$, where $H$ counts all occupied labels. This uses the same translate argument as the accepted four-residue-class extraction. [Four-class extraction, Lemma 1](../lower-structured/NOTES.md) · [Swarm torus formulation, Lemmas 1–4](../NOTES.md)

In a fibre of size $k\ge1$,

$$
 \mathbf{1}_{\{k>0\}}=k-\binom k2+\binom{k-1}{2}.
$$

The last term counts exactly the pairs that are nonconsecutive in the increasing list of the fibre. Each three-term progression in the fibre supplies one such pair. Its endpoints determine its middle, so these charges are distinct. The empty fibre contributes zero to all counts.

A point is retained with probability $1/2$. For two distinct inputs $x,y$, the pair $z_x,z_y$ is uniform on the two-torus, since $z_x$ is uniform independently of $\theta$ and $(y-x)\theta$ is uniform. Thus their probability of sharing a retained label is $mh^2=1/(4m)$.

For a progression $x,x+d,x+2d$, let $u$ be the centered representative of $d\theta$. If all three images lie in one $J_j$, their successive differences in that interval are both $u$, since $h\le1/2$. For each $u$, the measure of starting positions giving this event in that interval is $(h-2|u|)_+$. The probability summed over labels is exactly

$$
 m\int_{-h/2}^{h/2}(h-2|u|)\,du=mh^2/2=1/(8m).
$$

Summing the fibre identity gives (1). The three-point collision probability also appears in the earlier progression computation. Inequality (1) uses it simultaneously for all progressions by charging endpoints. [Progression collision formula, §2 of the earlier torus calculation](../NOTES.md) · [Exact three-point integrals](../beyond2/NOTES.md)

**Asymptotic form.** If $P(A)/N^2\ge\rho-o(1)$ uniformly in a family, with $0\le\rho<1$, then

$$
 \liminf \frac{s(A)}{\sqrt N}\ \ge\ \frac{2}{\sqrt{27(1-\rho)}}. \tag{2}
$$

Indeed, take a prime $q\sim\sqrt{cN}$, which exists by the prime number theorem for any fixed $c>0$. In $\mathbb Z/(q(q-1))\mathbb Z$, Ruzsa's Sidon set has size $q-1$. Under the Chinese remainder isomorphism it is the graph of $i\mapsto g^i$ for a generator $g$ of $\mathbb F_q^\times$. Equality of pair sums on the graph fixes both the sum and the product of the field entries, hence their unordered pair. Substitution in (1) gives $1/(2\sqrt c)-(1-\rho)/(8c^{3/2})$ in the limit. It is maximized at $c=3(1-\rho)/4$, proving (2). At the original $c=3/4$ the coefficient is already $c_0+\rho/(3\sqrt3)$. A literal coefficient above $0.385=77/200$ in (2) needs only $\rho>83/160083$, by squaring. [Park, §§2–3, including the cyclic construction](https://doi.org/10.5281/zenodo.24528338)

## 2. Counting progressions when the sumset is small

We use the following finite form of triangle removal. A simple graph on $v$ vertices that requires at least $\varepsilon v^2$ edge deletions to destroy all triangles has at least $T(\varepsilon)v^3$ **unordered** triangles. For $0<\varepsilon\le1$, the following is the positive explicit constant in the pinned Mathlib proof. Put

$$
 t=\varepsilon/8,\quad l=\lceil4/\varepsilon\rceil,\quad
 j=\lfloor4/t^5\rfloor,\quad
 u_0=\max(7,l,1+\lfloor\log_4(100/t^5)\rfloor).
$$

Define $u_{i+1}=u_i4^{u_i}$, $B_*=u_j16^{u_j}$, and

$$
 T(\varepsilon)=(1-\varepsilon/4)
              \left(\frac{\varepsilon}{16B_*}\right)^3 .
$$

Mathlib takes the minimum with $1/(2l^3)$. Since $l\le5/\varepsilon$ and $B_*\ge1$, the displayed term is the smaller one. The recurrence permits exact specification of the rational for rational inputs without expanding the tower. [Mathlib, triangle removal and triangle count](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Triangle/Removal.lean) · [Mathlib, regularity bound](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Regularity/Bound.lean)

**Lemma 2.** Suppose $N\ge1$, $X,Z\subset\mathbb R$ are finite, and at least $\gamma N^2$ ordered pairs $(a,b)\in A^2$ satisfy $b-a\in X$ and $b+a\in Z$, where $0<\gamma\le1$. For any positive integer $C$ with $|X|+N+|Z|\le CN$,

$$
 P(A)\ \ge\ \frac{C^3 T(\gamma/C^2)N^2-N}{2}. \tag{3}
$$

*Proof.* Use tagged copies of $X,A,Z$ as the three parts of a graph. Insert the three edges of $(b-a,b,b+a)$ for each qualifying pair. Its first two vertices recover $a,b$, as do its last two. From the two outside vertices recover $b$ as their average and $a$ as half their difference. Thus the designated triangles are edge-disjoint, even when numerical values in different parts coincide. Pad with isolated vertices to exactly $CN$. Triangle removal applies with $\varepsilon=\gamma/C^2$.

For any graph triangle $(x,b,z)$, the edges certify that $p=b-x$, $r=z-b$, and $q=(z-x)/2$ belong to $A$. They satisfy $p+r=2q$. For fixed $b,p,q,r$ the outside vertices are forced. There are $N+2P(A)$ oriented solutions $p+r=2q$, including the $N$ constant ones. Hence the number of triangles is at most $N(N+2P(A))$. Combining the two counts proves (3).

*Proof of Theorem 1.* Take $X=A-A$, $Z=A+A$, and $\gamma=1$. For each $d\in A-A$ fix $u_d-v_d=d$ with $u_d,v_d\in A$. The map $(d,b)\mapsto(u_d+b,v_d+b)$ injects $(A-A)\times A$ into $(A+A)^2$, since the image difference gives $d$ and then either coordinate gives $b$. Thus $|X|\le K^2N$. Put $C=\lceil1+K+K^2\rceil$ and $\rho_K=C^3T(1/C^2)/2$. Formula (3) gives $P(A)/N^2\ge\rho_K-1/(2N)$. Also $0<\rho_K<1$, for instance from $T(1/C^2)\le1/(2(4C^2)^3)$. At $c=3/4$, §1 gives a limiting gain $\rho_K/(3\sqrt3)>\rho_K/6=\kappa_K$. The strict slack gives the claimed eventual inequality. For instance, at $K=4$ the regularity recurrence has $2{,}186{,}265{,}359{,}574{,}761{,}472$ iterations. A bounded-doubling core of size at least $\alpha N$ also suffices, since all of its progressions count in $P(A)$, giving limiting progression density at least $\alpha^2\rho_K$.

## 3. Sets with large additive energy

**Theorem 3.** Write $E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}$. If $E(A)\ge\eta N^3$ for fixed $0<\eta\le1$, (3) holds with $C=\lceil1+8/\eta\rceil$ and $\gamma=(\eta/4)^2$. In particular (2) gives a fixed gain for all these sets. Cauchy–Schwarz gives $E(A)|A+A|\ge N^4$, so every set in Theorem 1 also meets the energy hypothesis with $\eta=1/K$.

*Proof.* Set $\alpha=\eta/4$. Let $S,D$ be the sums and differences, respectively, having at least $\alpha N$ ordered representations in $A^2$. Each set has size at most $N/\alpha$. In an energy quadruple consider

$$
 s=a+b=c+d,\qquad e=a-c=d-b,\qquad f=a-d=c-b .
$$

At most $\alpha N^3$ quadruples have $s\notin S$, since the sum of squared multiplicities of the unpopular sums is at most $\alpha N$ times the sum of all multiplicities, $N^2$. The same argument for the two difference representations applies to $e\notin D$ and to $f\notin D$. At least $\alpha N^3$ quadruples remain. Some $f\in D$ occurs in at least $\alpha^2N^2$ of them. With this $f$ fixed, $(a,b)$ determines $c=b+f$ and $d=a-f$. Each resulting pair satisfies $b+a\in S$ and $b-a=-e-f\in-D-f$. Use $X=-D-f$ and $Z=S$ in Lemma 2.

Writing $r_{A+A}(s)$ for the number of ordered representations of $s$, one has $N+2P(A)=\sum_{q\in A}r_{A+A}(2q)\le\sqrt{NE(A)}$ by Cauchy–Schwarz, because $q\mapsto2q$ is injective. Thus a sequence with $E(A)=o(N^3)$ has $P(A)=o(N^2)$, and the converse follows from Theorem 3 along subsequences. Any sequence approaching $c_0$ must lie in this sparse-energy regime.

## 4. Short integer models

**Proposition 4.** Suppose $N\ge2$ and $s_2=|A+A|<(5N-3)/2$. There is an integer model of $A$ in $[0,s_2-N]$. For any prime $q$ with $q(q-1)\ge s_2-N+1$, one has $s(A)\ge N/q$.

*Proof.* Normalize the integer model by translating its minimum to zero and dividing by the gcd of its differences. Let $L\ge1$ be its maximum. Its image $D$ in $\mathbb Z/L\mathbb Z$ contains zero, generates the group, and has $d=N-1$ elements. Reduction identifies $a$ and $a+L$ in the sumset at each of the $N-2$ interior points. It also identifies the three sums $0,L,2L$. These losses occur at distinct residues, so $|D+D|\le s_2-N<3d/2$.

For each $h=u-v\in D-D$, the translates $u+D,v+D\subset D+D$ meet in more than $d/2$ points. Equivalently, $|D\cap(D+h)|>d/2$. For $h,k\in D-D$, the two sets $D\cap(D+h)$ and $D\cap(D-k)$ therefore intersect. This gives $h+k\in D-D$. Hence $D-D$ is a subgroup and equals the whole group, since it contains $D$. Summing the intersection counts over $h$ gives $d^2>Ld/2$. Thus $D$ and $y-D$ intersect for every residue $y$, giving $D+D=\mathbb Z/L\mathbb Z$. Now $L=|D+D|\le s_2-N$.

Reduction modulo $q(q-1)\ge L+1$ is injective on the integer model. Averaging translates of the cyclic Sidon set in §1 gives at least $N(q-1)/(q(q-1))=N/q$ points. This proves the finite claim. Choose the least such prime for the upper bound $s_2-N+1$. For fixed $2\le K<5/2$ and $s_2\le KN$, the prime number theorem gives $s(A)\ge(1/\sqrt{K-1}-o(1))\sqrt N$, uniformly. Throughout the finite range $s_2<(5N-3)/2$ the limiting lower coefficient is at least $\sqrt{2/3}>4/5$. This proves the numerical claim in Theorem 1.

**Proposition 4′ (the Freiman $3k-4$ range).** Suppose $N\ge2$ and $s_2=|A+A|\le 3N-4$. Every integer model of $A$ normalized to minimum zero and gcd one has maximum at most $s_2-N$. Consequently $s(A)\ge N/q$ for every prime $q$ with $q(q-1)\ge s_2-N+1$. For each fixed $2\le K<3$, uniformly over $s_2\le KN$,

$$
 s(A)\ge\left(\frac{1}{\sqrt{K-1}}-o_K(1)\right)\sqrt N .
$$

*Proof.* Take a normalized integer model $B$ as in §1 and Proposition 4, so $|B+B|=s_2$. Write $L=\max B$, $G=\mathbb Z/L\mathbb Z$, $D=B\bmod L$ and $S=D+D$. The bound on its diameter follows from the integer inequality

$$
 |B+B|\ \ge\ \min\{N+L,\,3N-3\}. \tag{4}
$$

There are $d=N-1$ residues in $D$. Each residue in $S$ has at least one lift in $B+B$. Above $D$ there are at least $N$ **additional** lifts, as counted in Proposition 4 using $0$ and $L$. Thus if $S=G$ we have $|B+B|\ge L+N$.

Suppose $S\ne G$. Let $H=\{g\in G:S+g=S\}$, $h=|H|$, and let $X$ be the image of $D$ in $G/H$. Write $r=|X|$ and $t=rh-d$, the total number of holes in the $r$ occupied cosets. The cyclic lemma proved below gives $|X+X|\ge 2r-1$. Since $0\in X$ and the gcd normalization makes $X$ generate $G/H$, some $c\in(X+X)\setminus X$ exists. Indeed, $X+X=X$ would make $X$ a subgroup and hence the whole quotient, forcing $S=G$ because $S$ is a union of $H$-cosets.

Choose $i,j\in X$ with $i+j=c$. The integer elements of $B$ above $i$ and $j$ form sets $U,V$ of size at least $h-t$ each. Their ordinary sums all lie above $c$, and at least $|U|+|V|-1\ge2h-2t-1$ are distinct. For this elementary sum bound, list the elements in increasing order and use $u_1+v_1<\cdots<u_{|U|}+v_1<\cdots<u_{|U|}+v_{|V|}$. Every other $y\in X+X$ contributes all $h$ residues of its $H$-coset. Since $c\notin X$, the $N$ additional lifts above $D$ also lie in these other cosets. Altogether,

$$
 |B+B|\ge N+(|X+X|-1)h+(2h-2t-1)
      \ge N+2(rh-t)-1=3N-3 .
$$

This proves (4). If $s_2\le3N-4$, it gives $L\le s_2-N$. The cyclic Sidon translate from Proposition 4 now gives the finite $N/q$ bound. For fixed $2\le K<3$ and large $N$, $KN\le3N-4$. The least prime $q$ with $q(q-1)\ge(K-1)N+1$ satisfies $q\sim\sqrt{(K-1)N}$ by the prime number theorem. This choice works for every input with $s_2\le KN$. Taking $q(q-1)\ge2N-3$ in the same way gives the uniform coefficient $1/\sqrt2-o(1)$ throughout $s_2\le3N-4$. For fixed $K<2$ the hypothesis is eventually empty since $s_2\ge2N-1$.

The strict overlap used in Proposition 4 can fail inside this wider range. For $B=\{0,1,2,3,4,8\}$ one has $s_2=14=3N-4$ and $D=\{0,1,2,3,4\}\bmod 8$. The overlap $D\cap(D+4)=\{0,4\}$ has size $2<d/2$.

**Sharpness.** At $3N-3$ even the existence of an alternative short model can fail. Take $B=\{0,1,2,4,8\}$. Its twelve sums are $0,1,2,3,4,5,6,8,9,10,12,16$, so $s_2=3N-3$ and $s_2-N=7$. For any injective integer map $f$ preserving pair-sum equalities, $x+x=0+2x$ for $x=1,2,4$ forces $f(8)-f(0)=8(f(1)-f(0))$. Its absolute value is at least eight.

### The cyclic counting lemma

For a nonempty set $B$ in a finite cyclic group $G$, let $H$ be the stabilizer of $B+B$. If $B$ meets $r$ cosets of $H$, then $|B+B|\ge(2r-1)|H|$. This is the equal-summand case of Kneser's addition theorem.

*Proof.* It suffices to show $|B+B|\ge 2|B|-1$ when $B+B$ has trivial stabilizer. Indeed, the image of $B+B$ in $G/H$ has trivial stabilizer, since any period there lifts to a period of $B+B$. We prove this case by induction on $|G|$. It holds for $|G|=1$. Suppose $|G|>1$ and $S=B+B$ has trivial stabilizer but $|S|\le2|B|-2$. Then $S\ne G$.

For nonempty $T$ with $T+B\ne G$, write $\delta(T)=|T+B|-|T|$. Minimize $\delta(T)$, then $|T|$, and translate a minimizer $F$ to contain zero. Put $\kappa=\delta(F)$ and $f=|F|$. The set $E=-(G\setminus(F+B))$ is nonempty and $E+B$ is disjoint from $-F$, so $\delta(E)\le\kappa$. By minimality $\delta(E)=\kappa$ and $f\le|E|$, giving $2f+\kappa\le|G|$.

If $I=F\cap(F+g)$ is nonempty, then $|I+B|\ge|I|+\kappa$ since $I+B\subseteq F+B$. For $U=F\cup(F+g)$ this gives $|U+B|\le2(f+\kappa)-(|I|+\kappa)<|G|$. Both $I,U$ are therefore eligible for the minimum. Inclusion-exclusion and $I+B\subseteq(F+B)\cap(F+g+B)$ give $\delta(I)+\delta(U)\le2\kappa$. Hence $I$ also attains the minimum and $|I|\ge f$. Thus any two intersecting translates of $F$ coincide. In particular $F+g=F$ for $g\in F$, since $0\in F$. This makes $F$ a subgroup $J$.

Write $h=|J|$, $X=B\bmod J$, $r=|X|$, $Y=X+X$. For $i\in X$ let $t_i$ count the holes of $B$ in coset $i$. Since $B$ itself was eligible for the minimum,

$$
 (r-1)h=\kappa\le |S|-|B|\le |B|-2,\qquad
 t=\sum_i t_i=rh-|B|\le h-2 .
$$

In particular $2\le h<|G|$. The two slices above $i,j$ fill their whole sum coset whenever $(h-t_i)+(h-t_j)>h$, by pigeonholing inside $J$. This holds for every $i\ne j$. Among equal pairs only one $(b,b)$ can fail the test, since $2t_b\ge h$ at two indices would give $t\ge h$.

In both quotient cases $|Y|\ge2r-1$. If $Y\ne G/J$, apply $\delta(B+J)\ge\kappa$ to get $(|Y|-r)h\ge(r-1)h$. If $Y=G/J$ and $|Y|\le2r-2$, every $y\in Y$ has at least $2r-|Y|\ge2$ choices of first summand in $X\cap(y-X)$. At least one of these pairs fills the sum coset, giving $S=G$, a contradiction.

If all cosets above $Y$ were full in $S$, then $J$ would stabilize $S$. Thus one is partial. It must be $2b$, with $(b,b)$ its only representation in $X^2$. Its slice is a translate of $B'+B'$ where $B'\subseteq J$ is the translated $b$-slice of $B$. Every period of $B'+B'$ in $J$ stabilizes $S$, since every other $J$-coset is full or empty. Induction in $J$ now gives $|B'+B'|\ge2(h-t_b)-1$. Counting all the slices gives

$$
 |S|\ge (2r-2)h+2(h-t_b)-1
       \ge 2(rh-t)-1=2|B|-1 ,
$$

the required contradiction.

## 5. What remains for large doubling

There is also an elementary gain at the low end of the energy range. Let $F$ count four-element subsets with equal sums of two disjoint pairs. Each such set has just one possible pairing, since in increasing order the outer pair must have the same sum as the inner pair. Counting all orderings gives $E(A)=2N^2-N+4P(A)+8F$. Keep each input independently with probability $p\in[0,1]$. For each conflict in the sample, delete one of its points if all are still present. Taking expectations gives

$$
 s(A)\ge pN-p^3P(A)-p^4 F .
$$

For $E(A)\le14N^{5/2}$, use $p=1/(2\sqrt N)$, $F\le E(A)/8$, and $P(A)\le\sqrt{NE(A)}/2=O(N^{7/4})$. The resulting bound is $s(A)\ge(25/64-o(1))\sqrt N$, where $25/64>77/200$.

Proposition 10.5 of the October report optimizes this alteration for every fixed $C>0$ with $E(A)\le CN^{5/2}$. Taking the larger of its coefficient and that from averaging doubled fibres gives

$$
s(A)/\sqrt N\ \ge\
\max\left\{\frac34(2/C)^{1/3},\ c_0+\frac{1}{9\sqrt3+6C}\right\}-o_C(1).
$$

The alteration is stronger below $C\approx13.67590$ and the fibre estimate is stronger above it. Both hypotheses at the ends of the energy range can fail when $E(A)/N^{5/2}\to\infty$ and $E(A)/N^3\to0$. [October report, Proposition 10.5](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1890-L1969) · [Comparison and crossover](../lower-low-energy/differences.md#comparing-the-two-energy-bounds)

The earlier fourth-moment estimate also gives a gain at $m\sim3N/4$ when its normalized error $\rho_4$ is bounded below $1/81$ by a fixed margin. Its Proposition E gives $\rho_4\to\infty$ on integer sets of diameter $o(N^2)$ at this scale. The positive-energy result above covers the structured side. For example, the combination leaves open sequences with $E(A)/N^{5/2}\to\infty$, $E(A)/N^3\to0$, and large fourth-moment error. [Fourth-moment compression, Theorem D and Proposition E](../dichotomy/NOTES.md)

**Example 5.** The three criteria leave a common gap even when one is free to choose an integer model of the whole input. For $h\ge1$, take $B$ to be the integers with $2h$ ternary digits in $\{0,1\}$, allowing leading zeroes. Put $L=3^h$ and

$$
 G=\{0,\ldots,L\}\ \cup\ \{0,L,2L,\ldots,L^2\},\qquad A=B\cup G .
$$

Then $N\sim4^h$ since $|G|=2L$. Digitwise addition gives $B+B=[0,L^2-1]\cap\mathbb Z$, so $|A+A|/N\to\infty$. The squared sum multiplicities per digit add to $1^2+2^2+1^2=6$, giving $E(B)=6^{2h}$. Every quadruple meeting $G$ is specified by a choice of one of its four slots, its value there, and two other entries. Consequently

$$
 36^h\le E(A)\le36^h+4|G|N^2.
$$

In particular $E(A)/N^{5/2}\to\infty$ and $E(A)/N^3\to0$. Also $B$ is progression-free by ternary digit comparison, and the Cauchy–Schwarz bound in §3 applies to $P(A)$.

Every injective integer map preserving pair-sum equalities on $A$ has the form $x\mapsto u+vx$. On $[0,L]$ this follows from $j+0=(j-1)+1$. On the multiples of $L$ use $jL+0=(j-1)L+L$. For every remaining $x=jL+r$, $0\le r<L$, use $x+0=jL+r$ with both summands in $G$. Thus every normalized integer model has diameter $L^2=o(N^2)$. The Fourier relations defining $\rho_4$ satisfy $\sum_i\xi_i=0$ and $\sum_i\xi_i a_i=0$. These conditions are invariant under every injective affine change, so Proposition E gives the same lower bound on $\rho_4$ in every integer model.

The actual set has $s(A)\ge(1-o(1))\sqrt N$. On $B$ alone, reading its ternary digits in binary gives a bijection to $[0,4^h-1]\cap\mathbb Z$ preserving pair-sum equalities, since ternary addition of two words has no carries. Apply the cyclic translate construction of §4 to this interval and pull back. What remains open is a uniform gain on arbitrary inputs in the intervening energy range.

## Reproduction and sources

From the repository root run

```sh
python3 -B experiments/erdos530/lower-small-doubling/check.py
```

The checker evaluates 1,020 exact occupancy integrals on all nonempty subsets of eight sites, using the accepted rational quadrature. It counts triangles in 510 graphs on those inputs and checks the short-model bound on all 92 inputs satisfying its hypothesis. It checks the energy, diameter generators and binary map of Example 5 for $1\le h\le4$. For $K=2,9/4,5/2,4,10$ it prints the exact initial value, iteration count and rational prefactor of the removal bound. In a separate $116$-point affine copy of an interval with holes it checks every cyclic translate, giving mean $116/13$ and a verified Sidon subset of size $12$.

For (4) the checker runs through all 523,709 normalized integer sets with maximum at most 19. Of these, 76,439 satisfy $s_2\le3N-4$, including 68,861 outside Proposition 4. At $3N-3$ it checks all 6,720 injections of the five-point sharpness example into $[0,7]$. On affine copies of $\{0,\ldots,N-2,2N-4\}$, where $s_2=3N-4$, it checks every cyclic translate. For $N=11$, $q=5$ it finds mean $11/5$ and a Sidon witness of size four. For $N=61$, $q=13$ it finds mean $61/13$ and a witness of size eight.

The literature comparison uses the October report, Park and Bailleul–Riblet for lower bounds and cyclic extraction. Bailleul and Riblet's source bibliography lists G. A. Freiman, “The addition of finite sets” (1959), pp. 202–213, under the $3k-4$ entry. Freiman's original paper and a broader priority search were unavailable offline. Proposition 4′ includes proofs of (4) and of the cyclic counting lemma. Its asymptotic uses the prime number theorem. Phal and Gemini's interval percolation result gives an upper bound below one on the same normalized scale. [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
