# Fibre systems in the eight-block host at three quarters

The four-class hypothesis of Theorem 3″ fails at $c=3/4$. The split Singer ruler of the earlier two-interval construction has more than $e^{\sqrt M/6}$ sections outside all four classes. A separate 60-point example admits an exhaustive check of every parameter. Both families are carried by maps defined on a union of intervals. [The four-class hypothesis](../upper-structured-stability2/NOTES.md) · [Split rulers, Propositions 3a and 3b](../upper-structured-host/NOTES.md)

Theorem 2b excludes all sections near dense Sidon templates pulled back by a Freiman map on $B$ arithmetic progressions with a common step, for $B\log M=o(\sqrt M)$. The templates and the maps can be chosen after sampling the host. There can be exponentially many different fibre systems even for $B=1$. The proof counts containers for them. Theorem 3 gives a separate test that only assumes every transversal is Sidon. It brings the proposed mixed-shift block pairing from $0.54674\sqrt M$ to below $0.52019\sqrt M$ in expected hits and tests all 4,140 partitions of the eight blocks. The enlarged inverse hypothesis in §4 remains open. All proofs here are on paper. The stated finite comparisons have exact computational checks.

Write $I_M=\{0,\ldots,M-1\}$, $m=\sqrt M$, $\beta=3/(4\sqrt2)$ and $k=\lceil\beta m\rceil$. Independently delete each $x\in I_M$ with probability $d(x)=d_{\lfloor8x/M\rfloor}$, where $100d=(55,62,30,53,62,64,28,46)$. Denote the retained host by $A_M$. A seed is an integer Sidon set of size $k$, with repeated summands allowed in the Sidon condition. For disjoint nonempty fibres $F$, put
$$
 \mu=\sum_F\left(1-\prod_{x\in F}d(x)\right),\qquad
 D(S)=|S|-|\{F:F\cap S\ne\varnothing\}|.
$$
Thus $\mu$ counts expected hits and $D(S)$ counts exactly the deletions needed to make $S$ a section. [Fibre systems, Theorem G](../upper-structured-stability2/NOTES.md)

## 1. The four-class hypothesis

**Theorem 1.** For every sufficiently large even $M$, more than $e^{m/6}$ seeds fail the cyclic-template, few-free-sites, capped projected-progression and digit alternatives of Theorem 3″ at $c=3/4$. They can all be chosen from one translated two-interval ruler. Its inverse map to an integer interval carries each of them with zero edits.

**Proof.** Use Proposition 3b of the structured-host note. Put $L=\lfloor M/3\rfloor$, $W=2L$, and take its translated Singer ruler in $I_W$. Move its upper half right by $L$, obtaining an integer Sidon set $D\subset I_L\cup(2L+I_L)$ of size $d\sim\sqrt W$ containing 0 and 1. The three pair-sum bands start at $0,2L,4L$ and have width $2L-1$. Thus equality of sums determines how many summands came from the upper interval, and shifting back preserves the equality. Choose a uniform $k$-subset of $D$ containing $0,1,\max D$. We have $d/m\to\sqrt{2/3}$ and $k/d\to3\sqrt3/8<13/20$. The proof of Proposition 3b already excludes the cyclic, few-free-sites and digit alternatives for a fraction $1-e^{-\Omega(m)}$ of these subsets, with precisely the edits $m/300$ and $m/20$ used in the cyclic and digit classes. We check both cap-and-density choices in the original projected alternative. [Split-ruler construction and the three exclusions](../upper-structured-host/NOTES.md) · [Exact definitions of the two projected rows, §1](../upper-structured-stability2/NOTES.md) · [Singer sets, Bailleul–Riblet, §2](https://arxiv.org/abs/2605.03181)

A projected row has $M/2\le v\le 2M$, an injection $j\mapsto u+hj\bmod v$ from an interval of length $L'$, dense integer Sidon labels there, and $\sqrt{L'}\le H_0 k$. The two accepted interval covers have at most $e^{o(m)}$ containers, of sizes at most $K_0\sqrt{L'}$, where
$$
 (K_0,H_0)=
 \left(1+96/2000,101/100\right),\quad
 \left(115/108,201/200\right).
$$
Any row hitting $k-m/100$ distinct labels has $L'=\Omega(M)$ by distinct positive differences, so the covers apply uniformly. There are polynomially many choices of $v,L',u,h$. At most one pair in $D$ is congruent modulo $v$, since its only possible positive difference is $v$ and $D$ is Sidon. The lifted container therefore contains at most $K_0H_0 k+1<7d/10$ points of $D$ for large $M$. The last inequality holds in both rows, already with $k/d$ replaced by $13/20$. [Projected covers, Theorem B](../upper-structured-stability/NOTES.md)

For each fixed container the three forced points add at most three hits. Sampling the remaining sites without replacement has an exponentially small upper tail for a fixed positive fractional deviation from its mean. For instance, the expansion of the exponential moment in inclusion indicators is bounded by that of independent draws at the population hit fraction, by the falling-factorial formula. The required $k-m/100$ exceeds $7k/10+O(1)$ by $\Omega(m)$. Summing over the containers excludes both rows except for an $e^{-\Omega(m)}$ fraction.

There are $\binom{d-3}{d-k}\ge 2^{d-k}$ anchored subsets for large $M$. Indeed $2(d-k)\le d-3$, so disjoint pairs give two choices for each omitted site. Also $d-k>(13/50)m$ eventually, and $ (13/50)\log 2>(13/50)(2/3)>1/6$. Removing the exponentially small fraction leaves more than $e^{m/6}$ exceptions. The containing ruler before the translation has $d/\sqrt W\to1$. Its inverse on the two intervals gives the asserted fibres. ∎

**Exact finite witness.** Set $M=12800$. For $0\le i<60$, take the representative
$$
 b_i=\bigl(i+60((i-2^i)\bmod61)-778\bigr)\bmod3660,\qquad
 s_i=3840\lfloor b_i/1200\rfloor+(b_i\bmod1200).
$$
The 60 labels lie in $I_{3600}$ and form an integer Sidon set. These are the coordinates of Proposition 3a. Its cyclic-extension and window certificates exclude all 25,600 possible template periods, and give 3,870 poorly represented sites in the forced span. They verify failure of the first two alternatives. Inverting the translations on the three source intervals gives a Freiman map with a full-density integer template, since $60=\sqrt{3600}$. The block sums are separated by 3840 and each pair of within-block coordinates sums to at most 2398. [Accepted coordinate and extension checks](../upper-structured-host/check.py) · [Ruzsa's construction in Park, §2](https://doi.org/10.5281/zenodo.24528338)

For a digit section at least 55 sites would lie in two consecutive residue classes modulo $q\ge3$. Their 55 distinct Sidon labels give $L'\ge1+\binom{55}{2}$, whereas $q(L'-1)+1<M$. For $q=3,\ldots,8$ the largest counts in two consecutive residue classes are $40,30,24,20,20,18$. These are all possible $q$.

For a projected progression at least 59 sites must give distinct Sidon indices in a window of length at most $\lfloor(101\cdot60/100)^2\rfloor=3672$. A nonunit step of gcd $g$ puts them all in one class modulo $g$, with $2\le g\le 25600/(1+\binom{59}{2})$ by injectivity. No such class has 59 marks. For a unit step let $e$ be its inverse modulo $v$, up to sign. The residues $es_i\bmod v$ must fit in the index window after dropping at most one. Sort them on the circle. The largest gap after one removal is the largest sum of two adjacent gaps, including the wrap. Over $6400\le v\le25600$ and $1\le e\le v/2$, exactly 3,032 pairs pass this test including 1,403 units. For each unit that passes, start the index window in turn at each occupied residue and test exact integer pair sums, permitting the one omission in total. There are zero successful windows. Reflection and translation preserve integer Sidon indices, so the scan covers every possible orientation and starting point. [Exhaustive verifier](witness.py) · [Accepted index-window and removal routines](../upper-structured-stability2/search_alt3.py)

## 2. Freiman maps on a union of progressions

A Freiman map $\psi:U\to G$ into an abelian group preserves every equality of two-term sums in $U\subseteq I_M$, including doubles. Given a Sidon label set $T\subseteq G$, take the nonempty fibres $\{x\in U:\psi(x)=t\}$ for $t\in T$. Every section is Sidon, since its restriction of $\psi$ is injective and any pair-sum equality descends to $T$.

**Theorem 2a (mean).** Suppose $U$ is a union of at most $B=B_M\ge1$ finite arithmetic progressions with one common positive step, where $B=o(m)$. Uniformly over these domains, all abelian groups, all Freiman maps and all Sidon label sets,
$$
 \mu\le\left(\sqrt{13822219/50000000}+o(1)\right)m <0.52578m
$$
for all sufficiently large $M$. For $|U|<4M/5$ the squared leading coefficient is at most $267/1000$.

**Dense domains.** Let $H=M-|U|\le M/5$. Pairs in $U$ with the same difference $j$ have the same image difference $D_j$, by a cross-sum equality. For large $M$ there is an adjacent pair. For each $1\le j\le H$, among the $M-j-1$ possible starts of $x,x+j,x+j+1$, at most $3H$ are hit by the holes. Since $M-4H-1>0$, such a triple lies in $U$. Consequently $D_{j+1}=D_j+D_1$ and $D_j=jD_1$ up to $H+1$. Consecutive sites of $U$ have gap at most $H+1$, so $\psi(x)=h+xD_1$ throughout $U$. Extend this affine map to $I_M$, enlarging each fibre. In finite order $v$, the labels in the relevant coset pull back to a Sidon set modulo $v$. In infinite order the fibres are singletons over an integer Sidon set. The accepted full-interval estimate gives the stated coefficient for every order. It uses the maximum of the squared hit-weight integral over $v/M\in[1/4,1]$, attained at $3/4$. Smaller periods give at most $m/2+O(1)$ labels, and singleton fibres give the endpoint integral at 1. [Full-interval rigidity and mean, Proposition 2](../upper-fibre-pairs/NOTES.md) · [Exact block moments](../upper-hosts/check.py)

**Sparse domains.** Put $w(t)=1-\prod_{x\in U:\psi(x)=t}d(x)$, with value zero off the image. The following rational costs, in block order, control the sum of squares:
$$
 100c=(25,20,50,26,20,19,52,32),\qquad
 \left(1-\prod_{i\in J}d_i\right)^2\le\sum_{i\in J}c_i                       \tag{1}
$$
for every multiset $J$ of block indices. A multiset of size at least six costs at least 1.14. At sizes one through five the checker takes the minimum over all 1,286 multisets with repetitions, using integer fractions. The smallest slack is $1/625$. The empty case is equality. Summing (1) over all labels counts each domain site once. Each block has $M/8+O(1)$ sites, and omitting $M/5$ sites saves at least $19M/500$. Thus
$$
 \sum_t w(t)^2 \le (61/200-19/500)M+O(1)=(267/1000)M+O(1).               \tag{2}
$$

Write the progressions disjointly by merging overlapping index intervals in each residue class of the common step $q$. On each progression the labels are $h_i+jg$ with the **same** increment $g$. Whenever both adjacent pairs exist this follows from $x+(y+q)=(x+q)+y$. Singleton progressions allow any increment. If all are singletons use $g=0$. Splitting at the host block boundaries leaves at most $8B$ segments of constant deletion probability. Along a segment the multiplicities of its labels change under translation by $g$ only at its start and just past its end. This holds also for a segment traversing a finite cyclic orbit several times, by cancelling consecutive terms. Hence $w(t)\ne w(t-g)$ at at most $R=16B$ labels.

Put $T'=T\cap\psi(U)$ and $n=|T'|$. A transversal is an integer Sidon set in $I_M$, so $\binom n2\le M-1$ and $n=O(m)$. Take $u=\lceil M^{3/4}/\sqrt B\rceil$, giving $n/u=o(1)$ and $Bu=o(M)$. If the order $v$ of $g$ is smaller than $u$, the labels meet at most $B$ cosets of $\langle g\rangle$. Their populations $n_i$ satisfy $\sum n_i(n_i-1)\le v-1$, since all the nonzero within-coset ordered differences are distinct in the same subgroup. Cauchy–Schwarz gives $n\le B+\sqrt{Bv}=o(m)$.

For order at least $u$, including infinite order, put
$$
 N_z=|\{(t,j):t\in T',\ 0\le j<u,\ t+jg=z\}|,\qquad
 W_z=\max_{0\le j<u}w(z-jg).
$$
Two distinct shifts prescribe a nonzero difference of labels, realized at most once. Thus $\sum N_z^2\le un+u(u-1)$. Also $W_z=w(z)$ except within $u$ translates of the jump set, so $\sum W_z^2\le\sum w^2+Ru$. These sums are finite even in an infinite group. Cauchy–Schwarz now gives
$$
 \mu\le u^{-1}\sum_z N_zW_z\le
 \sqrt{1+n/u}\,\sqrt{\sum_t w(t)^2+Ru}.
$$
Together with (2) this proves the sparse estimate. The error is uniform for the given budget $B_M$. ∎ [Sliding-window difference count along progressions](../upper-fibre-uncapped/NOTES.md) · [Phal and Gemini, sliding-window bounds](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

**Theorem 2b (simultaneous exclusion).** Fix a budget $B=B_M\ge1$ with $B\log M=o(m)$. With probability $1-\exp(-\Omega(m))$, $A_M$ contains no $k$-point set $S$ with $D(S)\le m/500$ for any system of Theorem 2a with either of the following label templates.

- $G$ is a finite abelian group of order $v\le2M$ and $T$ is a Sidon subset of size at least $(1999/2000)\sqrt v$.
- $G=\mathbb Z$ and $T$ is an integer Sidon subset of an interval of $v\le2M$ consecutive sites of size at least $(1-10^{-5})\sqrt v$.

**Proof.** First cover the labels. For $a=1999/2000$ define
$$
 b(a)=\frac{a(1-a^2)}{2a^2-1}=\frac{7994001}{7984004000}.
$$
The cyclic cover of Theorem 1 in the structured-host note extends to every finite abelian group of order $v$. Here are the details that permit arbitrary torsion. Fix a Sidon seed $P$ of size $l=\lceil a\sqrt v\rceil$, and let $E$ be the missing nonzero ordered differences, of size $e=v-1-l(l-1)$. Put $r=\lceil v^{1/4}\rceil$. For $x\notin P$ write $R(x)$ for the number of ordered representations $x=s+t-u$ in $P$. Let $X$ be the outside sites with $R(x)<r$ and $z=|X|$. For each $x\in X$, more than $l-r$ values of $s-x$ with $s\in P$ belong to $E$, since each nonzero difference of $P$ has at most one ordered representation. Count these incidences by $f(d)$ for $d\in E$ and put $F=\sum f(d)$. Two distinct $x,x'\in X$ have at most one partner pair $s,s'\in P$ with $s-x=s'-x'$. Thus
$$
 (l-r)z\le F,\qquad F^2\le e\sum f(d)^2\le e\bigl(F+z(z-1)\bigr).
$$
For $z>0$, monotonicity of $F^2/(F+z^2)$ gives $z\le e(l-r)/((l-r)^2-e)=(b(a)+o(1))\sqrt v$. The denominator is positive for large $v$.

For an outside site with $R(x)\ge r$, each representation gives a subset of at most three seed points whose presence forbids $x$. At most 27 representations give one subset. Each point belongs to at most two such subsets, since a positive slot fixes a nonzero difference and the negative slot fixes an unordered sum. Thus at least $r/162$ witnesses have disjoint supports. Select each element of $P$ with probability $v^{-1/16}$. The probability of missing all witnesses for a particular site is at most $\exp(-v^{1/16}/162)$. A union bound over sites and Markov's inequality on sample size give a subset $J\subset P$ of size $O(v^{7/16})$ whose one-step container $\{x:J\cup\{x\}\text{ is Sidon}\}$ lies in $P\cup X$. Any larger Sidon template containing $P$ lies in this container. Enumerating the fingerprints $J$ gives $\exp(O(v^{7/16}\log v))$ containers. For each retained container choose one certifying $P$ before sampling the host. At most $(b(a)+o(1))\sqrt v$ other labels remain. All bounds are uniform in the group. [Cyclic cover and disjoint-witness argument](../upper-structured-host/NOTES.md)

For integer labels translate the target interval to $I_v$. The accepted interval theorem with $\tau=10^{-5}$ covers every eligible $T$ by $\exp(O_\tau(v^{1/3}(\log v)^{4/3}))$ containers of size at most $(1+96\tau)\sqrt v$. Each container used has a certifying Sidon subset $P$ of size at least $(1-\tau)\sqrt v$. Its excess is at most $97\tau\sqrt v$. We only need the large-$v$ estimates. Any hypothetical $S$ requires $k-m/500$ different labels in a Sidon set, forcing $v=\Omega(M)$ by counting positive integer differences or nonzero group differences. [Interval cover with $K=96$](../upper-large-deficit/NOTES.md)

Next count the maps. The starts, lengths and common step of the domain progressions have $M^{O(B+1)}$ choices. Singletons admit step one when they are the whole description. Up to isomorphism there are $\exp(O((\log M)^2))$ finite abelian groups of order at most $2M$, by their decomposition into at most $\log_2(2M)$ cyclic factors. For each group there are at most $v^{B+1}$ choices of starts and common increment for the labels. Keep the descriptions that give a Freiman map. For an integer target, first trim each progression to the preimage of $I_v$. This is an index interval, possibly empty, since its labels form an arithmetic progression. Trimming preserves every fibre over $T$ and preserves the Freiman property. All remaining starts lie in $I_v$. The common increment has absolute value less than $v$ if two consecutive points remain on any progression, and may be set to zero otherwise. Thus there are $\exp(o(m))$ choices in total, including all group or interval containers.

For any one of these choices, hits of the distinct nonempty fibres over the container are independent. There are $O(m)$ of them. Its certifying set $P$ contributes at most $0.52578m$ to the mean by Theorem 2a. Each extra label contributes at most one. The numerical slack is
$$
 0.52578+\sqrt2\max\{b(a),97/100000\}+1/500+1/1000 < \beta.
$$
The checker verifies it by squaring rational bounds, using $\sqrt2<283/200$. A section up to $m/500$ deletions requires at least $k-m/500$ hits. Hoeffding's inequality bounds its probability by $\exp(-\Omega(m))$, uniformly in the description. A single union bound over the containers proves the assertion. ∎

**Counting the systems themselves.** For primes $p\to\infty$ take $M=v=p(p-1)$, the identity map to $\mathbb Z/v$, and a Ruzsa set of $p-1$ labels. Its $\lceil a\sqrt v\rceil$-subsets are all eligible and give distinct singleton systems. Their number is $\exp((H(a)+o(1))m)$ by the binomial formula and Stirling, where $H(a)=-a\log a-(1-a)\log(1-a)>0$. At $p=4001$ one already gets exactly 4,000 such subsystems of size 3,999 inside the one specified ruler. This explains why counting the raw systems fails even at complexity one. [Ruzsa construction in Park](https://doi.org/10.5281/zenodo.24528338) · [Finite count](check.py)

## 3. A test for transversals with different block shifts

Here there is no assumption of a map on an ambient domain. First take $M=8L$. Fix a partition $\mathcal P$ of the eight block indices $0,\ldots,7$. A fibre of type $P\in\mathcal P$ in column $x\in I_L$ has options $\{x+bL:b\in P\}$. Take any disjoint family of these fibres such that **every** transversal is integer Sidon. Columns for different fibres may coincide. The hit probability of a fibre of type $P$ is $w_P=1-\prod_{b\in P}d_b$.

For $0\le s\le7$ put
$$
 (A_s)_{PQ}=\tfrac12\bigl({\bf1}_{s\in P-Q}+{\bf1}_{-s\in P-Q}\bigr).
$$
In particular $A_0=I$. Let $a_P(z)$ count the fibres of type $P$ with columns in $[z,z+u)$, for an integer $u\ge1$. We regard $a(z)$ and $w$ as column vectors.

**Difference count.** If there are $n$ fibres, for each $s$ one has
$$
 \sum_{z\in\mathbb Z} a(z)^{\mathsf T}A_s a(z)\ \le\ u^2+175nu.              \tag{3}
$$

**Proof.** Summing over all ordered pairs makes symmetrization immaterial, so use the indicator $s\in P-Q$. For each pair of types with this property fix one pair of blocks realizing the shift. For distinct fibres $f,g$ with these types, their chosen physical sites have difference
$t=sL+x_f-x_g$. Let $\varphi(j)=(u-|j|)_+$. Their contribution to the left side is $\varphi(t-sL)$. A fibre paired with itself contributes at most $u$, at most $nu$ altogether.

Each distinct physical difference costs at most its one tent weight and $\sum_t\varphi(t-sL)=u^2$. We bound the repetitions. Two distinct ordered pairs $(f,g),(h,k)$ giving the same $t$ must share a fibre. Otherwise the four options can all be selected in one transversal, contradicting uniqueness of nonzero ordered differences. The difference is nonzero because distinct fibres are disjoint. Fix a reference transversal with mark $r_f$ for each fibre. Every option differs from its reference by a multiple of $L$ with coefficient in $[-7,7]$. More precisely the option in block $b$ differs by $(b-b_f)L$, where $b_f$ is the reference block. Since both pairs realize the **same** block shift $s$, equality of physical differences implies
$$
 r_f-r_g-r_h+r_k=cL,\qquad |c|\le14,
$$
by taking the difference of the two reference block differences. For fixed $c$ count the four ways to share a fibre.

- If $f=h$, then $r_k-r_g=cL$ with $k\ne g$, giving at most one ordered pair of partners and $n$ possible common fibres. The case $g=k$ gives the same bound.
- If $f=k$, the sum $r_g+r_h=2r_f-cL$ gives at most two ordered partners per common fibre. If $g=h$, use $r_f+r_k=2r_g+cL$.

Thus there are at most $29(1+1+2+2)n=174n$ ordered comparisons. This also covers reversed pairs. Each repeated record beyond the first can be charged to a comparison and contributes at most $u$. Adding the diagonal gives (3). ∎ [Coincidence lemma for a single shift](../upper-fibre-pairs/NOTES.md)

**Theorem 3 (block partitions).** For 4,106 of the 4,140 partitions, every such system has $\mu\le(\beta-\epsilon)m$ for all sufficiently large $M$, for some common $\epsilon>0$. For the specific pairing $(01),(34),(57),(2),(6)$ one has
$$
 \mu\le\left(\sqrt{3063079961/11320000000}+o(1)\right)m<0.52019m .
$$
For the other 34 partitions constant nonnegative column profiles satisfy the limiting inequalities (3) with an objective strictly above $\beta$. Realizability of those profiles by Sidon transversals remains open.

**Proof.** Write $Q=\sum_s\lambda_s A_s$ for nonnegative coefficients summing to one. Suppose $ww^{\mathsf T}\preceq C Q$ in the positive-semidefinite order. Summing (3), applying this inequality and using $\sum_z w^{\mathsf T}a(z)=u\mu$ give
$$
 \mu^2\le C(L+u)(1+175n/u).
$$
Indeed at most $L+u-1$ windows have a nonzero count, so Cauchy–Schwarz bounds the square of their sum. A transversal has $n=O(\sqrt M)$ by distinct differences. With $u=\lceil M^{3/4}\rceil$, the squared leading coefficient in units of $M$ is at most $C/8$. To beat the host threshold it suffices that $9Q-4ww^{\mathsf T}$ be positive definite. This gives $C<9/4$ by continuity.

For the named pairing choose $Q=(3A_0+2A_1)/5$. In the displayed order of the five types,
$$
 5Q=\begin{pmatrix}
 5&0&0&1&0\\
 0&5&1&1&0\\
 0&1&3&0&2\\
 1&1&0&3&0\\
 0&0&2&0&3
 \end{pmatrix},
 \qquad 10000w=(6590,6714,7056,7000,7200)^{\mathsf T}.
$$
Its leading minors give $Q\succ0$. Taking $C=w^{\mathsf T}Q^{-1}w$ gives the stated rational square after division by eight. The single constraint $A_0$ gives $29891629/100000000$ instead, above $\beta^2=9/32$. This is the mixed-shift pattern left by the one-shift bound. [Original pairing and its unconstrained value, §7](../upper-fibre-pairs/NOTES.md)

For all partitions the verifier enumerates the unique part containing the least remaining index and recurses. The identity matrix certifies 3,361 partitions. For another 745 the test succeeds on at least one of the following convex combinations:
$$
 (3A_0+A_1)/4,\quad (3A_0+A_2)/4,\quad (4A_0+A_2)/5,\quad
 (17A_0+3A_1)/20,\quad (69A_0+17A_1+14A_2)/100.
$$
It verifies positive definiteness using exact successive Schur complements. Finiteness gives a common strict margin. For each remaining partition the accompanying table supplies a nonnegative integer vector $v$ satisfying
$$
 4(w^{\mathsf T}v)^2>9\max_{0\le s\le7}v^{\mathsf T}A_sv.
$$
Writing $a(z)=(u/\sqrt L)\alpha$ in the bulk makes each normalized budget $\alpha^{\mathsf T}A_s\alpha\le1$ and the normalized objective $\mu/m=w^{\mathsf T}\alpha/\sqrt8$. Set the constant vector $\alpha$ to $v/\sqrt{\max_s v^{\mathsf T}A_sv}$. This respects every quadratic budget $\le1$ and exceeds the required objective $3/2=\sqrt8\,\beta$. For example, for $(03),(14),(25),(6),(7)$ take all five entries equal to 1. The eight costs before rescaling are $5,5,5,5,4,3,2,1$. The squared mean coefficient allowed by that profile is $1150634241/4000000000>9/32$. These 34 vectors are witnesses about the relaxation. [All 34 exact profiles](block-profiles.csv) · [Partition and matrix verifier](blocks.py)

The same leading constants apply to the rounded blocks in every $I_M$. Take $L=\lfloor M/8\rfloor$ and replace $bL$ by $bL+e_b=\lceil bM/8\rceil$ with $0\le e_b\le7$, allowing only columns present in the named blocks. There are at most $L+1$ columns. For an ordered pair realizing block shift $s$, its physical difference $t$ satisfies $|t-sL-(x_f-x_g)|\le7$. Replacing its window weight by $\varphi(t-sL)$ costs at most $7n^2$, since the tent is 1-Lipschitz. For comparisons of equal $t$, the reference identity now has right side $cL+j$ with $|c|\le14$ and $|j|\le28$, by subtracting the two differences of option-to-reference offsets. The four shared-index counts still give $O(n)$ repetitions. Thus the error in (3) is $O(nu+n^2)=o(u^2)$ at the indicated window length. If options in the last partial column are clipped, discarding all fibres there costs at most eight hits. ∎

## 4. The enlarged inverse question and its tests

**Conditional reduction.** Fix $B_M\log M=o(m)$. Suppose that for every sufficiently large even $M$ all but at most $\exp(m/6)$ seeds obey one of the four alternatives of Theorem 3″, the accepted uncapped projected-progression alternative at its stated parameters, or the following condition. There is a union of at most $B_M$ common-step progressions in $I_M$, a Freiman map on that whole union, and a dense integer or finite abelian template as in Theorem 2b with $D(S)\le m/500$. Then $\ell(n)<(3/4)\sqrt n$ for all large $n$.

Indeed the existing simultaneous exclusions and Theorem 2b bound the total failure probability for the named classes by $\exp(-\Omega(m))$. An individual remaining seed survives with probability at most $(18/25)^k$, and $\beta\log(25/18)>1/6$, using $\log(25/18)>14/43$. Thus their union costs $\exp(-\Omega(m))$ as well. Passing to $n$ retained sites at $M=2n$ is the accepted fixed-size reduction in Theorem G. The coverage hypothesis in this paragraph remains unproved. [Four-class reduction and fixed-size host](../upper-structured-stability2/NOTES.md) · [Uncapped projected progressions, Theorem H](../upper-fibre-uncapped/NOTES.md)

| Seed family or adversarial test | Outcome |
|---|---|
| Two- and three-interval images of nearly full rulers, including the exponentially many thinnings in Theorem 1 | The physical pair-sum bands determine the sum of the interval indices. Shifting back therefore gives a Freiman map to the original integer ruler on two or three progressions. The asymptotic rulers have label density tending to one and every thinning has zero edits. The accepted estimate also handles the two-interval family at its weaker density $134/135$. [Propositions 3a and 3b](../upper-structured-host/NOTES.md) |
| Paired lifts $r,r+w$ with $r\in I_L$, $w=2L-1$, including arbitrary thinnings of the Ruzsa labels | On $I_L\cup(w+I_L)$ clipped to the host, reduction to the integer representative $r$ preserves pair sums, since two labels sum to at most $w-1$. The full translated ruler has $(p-1)/\sqrt L\to1$ for $L=p(p-1)$, even when only some of its labels are used. A genuine upper lift forces $L\le(M+1)/2$. This gives zero edits and two source intervals. [Paired lifts, Theorem A](../upper-structured-stability/NOTES.md) · [Uncapped and thinned lifts](../upper-fibre-uncapped/NOTES.md) |
| Base-three digits $qr+e$ with $q=3$ and $e\in\{0,1\}$ | The two progressions have common step 3. The sum of the two low digits lies in $[0,2]$, so the quotient map preserves pair sums. The Ruzsa parent of the asymptotic examples supplies the dense integer template. The earlier finite $M=15960$ witness uses the same quotient shape. [Exact digit witness and Theorems E and F](../upper-structured-stability2/NOTES.md) |
| Growing bases and iterated digits | For options $x_0+qj+e$ with $e\in E\subset I_q$ and $2\operatorname{diam}E<q$, equality of sums modulo $q$ forces equality of the two digit sums as integers, hence equality of the sums of the labels $j$. The domain uses at most $\lvert E\rvert$ common-step progressions. Iterating carry-free digits gives the same representation with $q$ the product of the bases. In fact for every $q\ge4$, even arbitrary digit options over integer Sidon quotient labels have only $(1/2+o(1))m$ possible fibres in the host. The quotient labels lie in an interval of length at most $M/4+2$, where the integer Sidon bound is $(1+o(1))\sqrt{M/4+2}$. This falls below $k-m/500$ uniformly, including for growing $q$. [Integer interval window bound, Lemma 6](../upper-hosts/NOTES.md) |
| Random subsets of near-extremal rulers | Theorem 1 treats random anchored thinnings that evade the earlier classification. Theorem 2b excludes thinnings of every eligible dense parent, uniformly over the thinning law and the chosen parent. A uniformly sampled $k$-site Sidon seed with no specified parent remains a separate inverse problem. |
| Multi-shift block groupings, with arbitrary Sidon transversals | Theorem 3 excludes a high-mean system for 4,106 patterns, including the proposed pairing. For the 34 remaining patterns the relaxed profiles pass the threshold. No actual high-mean Sidon system follows from a vector in that table. |
| The even–odd pairing of the uncapped-projection note | Its mean can exceed $\beta m$, but the accepted four distinct labels give a transversal with a repeated sum. This excludes it as a Freiman pullback over Sidon labels or as an example for Theorem 3. [Exact collision at $M=20200$](../upper-fibre-uncapped/NOTES.md) |

The unresolved instances include sparse label sets without an extension to a dense template, and systems whose option sets do not extend to a Freiman map on the prescribed number of common-step progressions. For a block partition, Theorem 3 bounds the mean of each fixed system. A simultaneous exclusion of arbitrary host-dependent choices of its column sets would require a further covering argument. An actual transversal-Sidon system with mean at least $(\beta+\eta)m$ for some fixed $\eta>0$ along infinitely many $M$ would put a seed in the host with high probability. The 34 profiles supply a finite list of tests for that possibility. [Transversal criterion, Proposition 1](../upper-fibre-pairs/NOTES.md)

## Reproduction

From the repository root run the following commands.

    python3 -B experiments/erdos530/upper-fibre-dichotomy/check.py
    python3 -B experiments/erdos530/upper-fibre-dichotomy/witness.py
    scripts/check.sh

The first checker uses rational arithmetic for the constants and all partition certificates. It also checks the increment induction on 38,444 finite domains, 7,354 finite group window instances, and all 1,365 four-fibre choices in a three-column slice of the mixed pairing, enumerating their transversals. The second checker reuses the accepted cyclic-extension and index-window routines. NumPy batches the bounded integer multiplications and residue sorting. No numerical optimization is needed to reproduce a result.

The offline sources used were Bailleul–Riblet for Singer sets, Park for the Ruzsa graph and Phal–Gemini for window and fingerprint arguments. A broader literature and priority check was unavailable. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
