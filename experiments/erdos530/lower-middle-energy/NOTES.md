# Sidon subsets at intermediate additive energy

Write $s(A)$ for the largest Sidon subset size of a finite real set, including doubled summands in the pair sums. Write $N=|A|$, $E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}$, and $c_0=2/(3\sqrt3)$ for the universal lower coefficient in the October 2026 sidon-palomar report and Park's independent November proof. The middle range means $E(A)/N^{5/2}\to\infty$ and $E(A)/N^3\to0$. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)

* The block family of energy asymptotic to $4N^{8/3}/3$ has $s(A)=(1+o(1))\sqrt N$. Its lower bound was already proved in the accepted note. Theorem 1 supplies a matching upper bound. [Distinct-difference lifting, final example](../lower-low-energy/differences.md#the-remaining-low-energy-regime)
* Theorem 2 gives coefficient $\sqrt{8/27}$ for much wider classes of full rows, including rows with additive relations among their labels. It gives $\sqrt{8\sigma/27}$ with arbitrary holes at density $\sigma$ under its stated hypotheses. Square row labels give the stronger $4/(3\sqrt3)$ and examples at every energy exponent strictly between $5/2$ and $3$.
* Theorem 4 applies the October report's modular separation criterion to a restriction of the input. Theorem 5 combines progression and pair gains in one lift. Any positive-density low-energy core gives an explicit gain on the scale of the whole input, regardless of its complement. Section 6 gives the exact limit of this combined estimate when the fraction of light pairs vanishes, even after optimizing over subsets and moduli. A uniform gain throughout that range remains open.

The results below are paper proofs with an exact finite checker. Park's argument averages occupied windows in a translate of a cyclic Sidon set. Here the row offset can be used as an integer coordinate in the target group, and the prime-field argument uses a parabola in two coordinates. [Park, Theorems 1 and 3](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet, compression and Singer covering](https://arxiv.org/abs/2605.03181)

## 1. The extremal size on the specified family

The October report attributes the fixed-row asymptotic upper bound to Riblet's Theorem 3.1(ii) and gives a window proof for fixed products. The estimate below makes the error explicit in $k,L$ and allows $k=o(L)$ to grow. [October report, Proposition 8.5 and its proof](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1237-L1273) · [Riblet, *Sidon sets in a union of intervals*](https://arxiv.org/abs/2202.01296)

**Theorem 1.** For positive integers $k,L$, if a set is covered by $k$ translates of an $L$-term arithmetic progression, all with the same nonzero real step, every Sidon subset has size $s$ satisfying
$$
 s\le\sqrt{kL}+\sqrt{ks}
 \quad\Longrightarrow\quad
 s\le\sqrt{kL}+\frac k2+\sqrt{k\sqrt{kL}+\frac{k^2}{4}}.                 \tag{1}
$$
In particular, for $k\ge2,\ L=k^2$ and
$$
 A_k=\{2L\,2^i+j:0\le i<k,\ 0\le j<L\},
 \qquad s(A_k)=(1+o(1))\sqrt{kL}.
$$
The same asymptotic holds for these binary rows whenever $k=o(L)$ and $kL\to\infty$.

**Proof.** Assign each chosen point to one covering progression and let $S_i\subseteq\{0,\ldots,L-1\}$ be the offsets assigned to row $i$. A nonzero difference between two chosen points has at most one ordered representation, since two different representations would give a nontrivial equality of two sums. Thus each positive offset difference occurs in at most one ordered pair across all within-row pairs.

For an integer $u\ge1$ count the representations $t=j+h$, $j\in S_i$, $0\le h<u$, in each row. The $k(L+u-1)$ counts sum to $us$. In their sum of squares the diagonal contributes $us$. An offset difference $1\le d<u$ contributes at most $2(u-d)$ across the rows. Cauchy–Schwarz gives
$$
 s^2u\le k(L+u-1)(s+u-1).
$$
For $s>0$ take $u=\lceil\sqrt{Ls}\rceil$. The two factors on the right are at most $\sqrt L(\sqrt L+\sqrt s)$ and $\sqrt s(\sqrt L+\sqrt s)$. Dividing proves the first inequality of (1), which also holds at zero. If $s>\sqrt{kL}$, square $s-\sqrt{kL}\le\sqrt{ks}$ and take the upper quadratic root to obtain the second. Its relative error tends to zero when $k/L\to0$. This counts windows separately in each progression and charges a difference only once across all of them. [Single-interval window argument, §2](../upper-canonical-deletion/NOTES.md#2-independent-sets-in-the-terminal-graphs)

For the lower bound, an equal sum in $A_k$ has equal offset sums, which lie in $[0,2L-2]$, and then equal sums of two powers of two. Binary expansion determines the unordered row pair, including a repeated row. Consequently $2L\,2^i+j\mapsto iL+j$ is a bijection onto $[0,kL)\cap\mathbb Z$ preserving equal pair sums. Ruzsa's Sidon set of size $q-1$ modulo $q(q-1)$ has representatives in that interval whenever $q(q-1)\le kL$. The prime number theorem allows $q\sim\sqrt{kL}$ from below. Pulling back gives the accepted lower bound and completes (1)'s application. At $k=100$, the prime $997$ gives an explicit 996-point subset and (1) gives the integer upper bound 1,370. [Accepted pullback and energy count](../lower-low-energy/differences.md#the-remaining-low-energy-regime) · [Park, Ruzsa construction](https://doi.org/10.5281/zenodo.24528338)

**Lean status of Theorem 1.** Lean-checked in `ErdosSwarm/Erdos530RowWindows.lean`: the window count $s^2u\le k(L+u-1)(s+u-1)$ for a Sidon subset of $k$ translates of an $L$-term progression (`sidon_card_sq_mul_le_of_progressions`; the step need not be nonzero) and the first inequality of (1) (`sidon_card_le_of_progressions`). Lean-checked in `ErdosSwarm/Erdos530BinaryRows.lean`: equal pair sums in $A_k$ have equal offset sums and the same unordered row pair (`binaryRows_sum_eq`), the pullback of a Sidon set in $[0,kL)$ (`exists_sidon_binaryRows`), hence a Sidon subset of $A_k$ of size $p-1$ for every prime $p$ with $(p-1)^2\le kL$ (`exists_sidon_binaryRows_of_prime`, through the accepted `pred_prime_le_h_sq`; the instance $k=100$, $p=997$ gives 996 points). Not in these files: the second implication of (1), which is the separate Lean lemma `ErdosSwarm.Erdos530Window.window_bound` (task t-fbb0199375). Still a paper proof: the asymptotic $s(A_k)=(1+o(1))\sqrt{kL}$ for $k=o(L)$, which needs primes $p\sim\sqrt{kL}$ (the prime number theorem, not in this repository).

## 2. Projection of rows with arbitrary labels

Suppose the points of $A$ have distinct coordinates $(x,j)$, where $x$ ranges over $k$ integer labels $X$ and $j\in J_x\subseteq\{0,\ldots,L-1\}$. We require that every equality of two sums in $A$ gives equality in both coordinates. For example, $Tx+j$ has these coordinates for every integer $T\ge2L$. Let $n_x=|J_x|$ and $\sigma=N/(kL)$. All conclusions apply to a subset of a real input having such coordinates. A map *preserves sums* if it takes equal pair sums to equal pair sums.

**Theorem 2.** Let $q$ be prime, $m=q(q-1)\ge L$, and for each pair of rows $x<y$ write $g=\gcd(y-x,m)$. Put $n_x(r;g)=\#\{j\in J_x:j\equiv r\pmod g\}$. Then
$$
 s(A)\ge \frac1q\left[N-\frac1m\sum_{x<y}
       g\sum_{r\bmod g}n_x(r;g)n_y(r;g)\right].                         \tag{2}
$$
For full rows the summand is exactly $L^2+v(g-v)$, where $v=L\bmod g$. If the row labels are distinct modulo $q$, arbitrary holes satisfy
$$
 s(A)\ge \frac Nq\left[1-\frac{(k-1)(L+q-2)}{2m}\right].               \tag{3}
$$

Suppose now that $kL\to\infty,\ k=o(L)$, and $\sigma$ is bounded below by a positive constant. Write $D=\max(2,\max X-\min X)$. If $k\log D=o(\sqrt{kL})$, then
$$
 \frac{s(A)}{\sqrt N}\ge c_0\sqrt{2\sigma}-o(1).                         \tag{4}
$$
The same conclusion holds for arbitrary **real** row labels admitting sum-preserving coordinates as above whenever $k^3=o(L)$, with no diameter assumption. For full rows the gain in the limiting coefficient is $(\sqrt2-1)c_0$. For $\sigma\ge\sigma_0>1/2$, half of $(\sqrt{2\sigma_0}-1)c_0$ is an eventual positive gain. If these rows describe an $\alpha$-fraction of a larger input, the coefficient on the larger input's scale is $c_0\sqrt{2\alpha\sigma}-o(1)$.

**Proof of (2)–(3).** For $t$ uniform modulo $m$, use the sum-preserving map
$$
                        (x,j)\longmapsto tx+j\pmod m .
$$
There are no collisions within a row. Two points in different rows collide when $t(y-x)\equiv j-j'\pmod m$. This congruence has $g$ solutions if $g\mid j-j'$, and zero otherwise. The expected number of unordered colliding pairs is exactly the sum subtracted in (2). The number of occupied residues is at least $N$ minus that pair count, since a fibre of size $b\ge1$ loses $b-1\le\binom b2$ points. A uniform translate of Ruzsa's cyclic Sidon set contains each residue with probability $(q-1)/m=1/q$. Choose one preimage for each occupied residue in the translate. The map preserves equalities and the labels are Sidon, so the chosen points are Sidon. Averaging proves (2).

For a complete length-$L$ row write $L=ag+v$. There are $v$ counts of size $a+1$ and $g-v$ of size $a$. Multiplying the sum of their squares by $g$ gives $L^2+v(g-v)$. For arbitrary holes each count is at most $\lceil L/g\rceil$. If $q\nmid y-x$, then $g\mid q-1$, so the summand is at most $(L+q-2)\min(n_x,n_y)$. Now $\sum_{x<y}\min(n_x,n_y)\le (k-1)N/2$, proving (3).

**Finding the prime.** Write $Q=\sqrt{3kL/2}$. For fixed $\eta>0$ consider primes in $[Q,(1+\eta)Q]$. Reducing $X$ modulo $q$ loses at most the number of unordered pairs congruent modulo $q$. Consequently
$$
 \sum_q (k-|X\bmod q|)\log q
 \le\sum_{x<y}\log(y-x)\le \binom k2\log D .                              \tag{5}
$$
Each prime charged to a pair divides its positive difference. The prime number theorem gives $(\eta+o(1))Q/\log Q$ primes in this interval. Some prime loses $O_\eta(k^2\log D/Q)=o(k)$ rows. Taking $\eta\downarrow0$ by a diagonal choice gives $q\sim Q$ and still $o(k)$ lost rows. Keep one row per residue, losing at most $o(kL)=o(N)$ points. We have $m\sim3kL/2$ and $q/L\to0$. In (3) the parenthesis is at least $2/3-o(1)$, giving (4). Alternatively (3) works whenever some $q\sim Q$ has $|X\bmod q|=k-o(k)$, irrespective of the diameter.

**An integer model for arbitrary row labels.** Index the real labels by $x_1,\ldots,x_k$. Form the integer matrix whose rows record all their relations $x_i+x_j=x_s+x_t$, with entries from $e_i+e_j-e_s-e_t$. Take $r$ independent rows and $r$ pivot columns with nonzero determinant $d$. For each free column assign that free coordinate $d$, all other free coordinates zero, and solve for the pivots. Cramer's rule gives integer vectors spanning the real kernel. Their entries are bounded by $4^r$ by Hadamard's inequality, since each relation row has Euclidean norm at most four. The empty pivot minor has determinant one.

At every pair of indices some basis vector distinguishes them, since the real label vector in the kernel does. Form an integer linear combination of the basis vectors, choosing its coefficients independently and uniformly from $0,\ldots,\binom k2$. Conditional on the other coefficients, a pair coincides for at most one value of a coefficient that distinguishes it. A union bound gives positive probability of distinguishing all pairs. The coordinate diameter is at most $2k\binom k2 4^r\le k^3 4^k$. These integer coordinates preserve all row sum equalities, and the offsets stay as given. Thus $\log D=O(k)$, so $k^3=o(L)$ suffices in (5). For $k=1$ a single integer label suffices.

**Lean status of Theorem 2.** Lean-checked in [`ErdosSwarm/Erdos530RowProjection.lean`](../../../ErdosSwarm/Erdos530RowProjection.lean): inequality (3), for a finite set $B$ of any additive commutative monoid with row coordinates as above, a prime $p$ with $L\le p(p-1)$ and row labels that are distinct modulo $p$ (`exists_sidon_subset_of_rows` for labels in $\mathbb Z/p$, `exists_sidon_subset_of_int_rows` for integer labels, both as $2p(p-1)N\le 2p^2(p-1)|S|+N(k-1)(L+p-2)$, and `exists_sidon_subset_real_of_int_rows` in the displayed form). The Lean proof averages only over the $p$ multipliers $t\equiv0\pmod{p-1}$, which in the coordinates $\mathbb Z/p\times\mathbb Z/(p-1)$ are the maps $(x,j)\mapsto(j-ux,\ j)$; this gives the same bound (3) without the gcd count. It uses the accepted Ruzsa set (`Erdos530.exists_ruzsa_sidon`), translate averaging (`Erdos530.exists_card_mul_card_le_card_mul_card_filter_sub_mem`) and the pullback `Erdos530PrimeField.exists_sidon_of_image_sidon`. Also Lean-checked, as steps of the note's own route from (2) to (3): the full-row identity $g\sum_r n(r;g)^2=L^2+v(g-v)$ (`full_row_residue_sq_sum`), the count $g\,n(r;g)\le L+g-1$ for a row with holes (`mul_residue_count_le`) and the bound $g\sum_r n_x(r;g)n_y(r;g)\le(L+g-1)\min(n_x,n_y)$ on the summand of (2) (`holes_summand_le`), all in [`ErdosSwarm/Erdos530RowResidues.lean`](../../../ErdosSwarm/Erdos530RowResidues.lean), and $2\sum_{x<y}\min(n_x,n_y)\le(k-1)N$ (`two_mul_sum_min_le` in [`ErdosSwarm/Erdos530RowPairs.lean`](../../../ErdosSwarm/Erdos530RowPairs.lean)). Lean-checked in [`ErdosSwarm/Erdos530RowPrime.lean`](../../../ErdosSwarm/Erdos530RowPrime.lean): display (5) for every finite set $Q$ of primes and integer labels of differences at most $D$, as $\sum_{q\in Q}(k-|X\bmod q|)\log q\le\binom k2\log D$ (`sum_lost_rows_mul_log_le`); the resulting prime $q\in Q$ losing $\ell$ rows with $\ell\,|Q|\log Q_0\le\binom k2\log D$ when every prime of $Q$ is at least $Q_0$ (`exists_prime_lost_rows_le`); inequality (3) after keeping one row per residue class, $2q(q-1)(N-\ell L)\le2q^2(q-1)|S|+N(k-1)(L+q-2)$ (`exists_sidon_subset_of_int_rows_mod`, with $\ell=k-k'$ and $k'$ the number of residue classes of the labels; `exists_sidon_subset_of_int_rows_zmod` counts them in $\mathbb Z/q$); and their combination `exists_prime_sidon_subset_of_int_rows`, a finite form of (4) whose only missing input is a lower bound for the number of primes in $Q=[Q_1,(1+\eta)Q_1]$. Inequality (2) with the exact gcd count, its full-row form and the passage from (2) to (3) are Lean-checked in [`ErdosSwarm/Erdos530RowGcd.lean`](../../../ErdosSwarm/Erdos530RowGcd.lean) (next paragraph). In [`ErdosSwarm/Erdos530RowChebyshev.lean`](../../../ErdosSwarm/Erdos530RowChebyshev.lean) the prime is chosen in Lean with no input about primes, by Chebyshev's bounds in a window $(Q_1,\mu Q_1]$ with $\mu>2$; this costs the constant, $\frac{6\sqrt{14}}{49}\sqrt\sigma$ in place of $c_0\sqrt{2\sigma}$ (paragraphs "Without the prime number theorem" and "Lean status of (4$'$)" below). The asymptotic evaluations are in [`ErdosSwarm/Erdos530RowAsymptotic.lean`](../../../ErdosSwarm/Erdos530RowAsymptotic.lean), for sequences of sets with integer row labels: (4$'$) is Lean-checked with no unproved input (`eventually_sidon_rows_chebyshev`), and the asymptotic (4) with $c_0\sqrt{2\sigma}$ is Lean-checked only conditionally (`eventually_sidon_rows_of_short_windows`), on the explicit hypothesis `hprimes` that for every $\mu>1$ the primes of $(y,\mu y]$ have weight $\theta(\mu y)-\theta(y)\ge e_\mu y$ for large $y$. Not Lean-checked: that hypothesis (the count of primes in short intervals; it follows from the prime number theorem, which is not proved in this repository), so the constant of (4) is unconditional only on paper; and the integer model for real labels (a paper proof).

**Lean status of (2).** Inequality (2) with the exact gcd count is Lean-checked in [`ErdosSwarm/Erdos530RowGcd.lean`](../../../ErdosSwarm/Erdos530RowGcd.lean) for integer row labels, a prime $p$ and $L\le m=p(p-1)$, with no hypothesis on the labels modulo $p$: `exists_sidon_subset_of_int_rows_gcd` gives a Sidon subset $S$ with $mN\le pm|S|+\sum_{X<Y}g\sum_{r<g}n_X(r;g)n_Y(r;g)$, $g=\gcd(Y-X,m)$, and `exists_sidon_subset_real_of_int_rows_gcd` is the displayed form. The proof is the one above (all $m$ dilations $t$; `card_filter_mul_eq_le` bounds the number of solutions of $t(y-x)\equiv j-j'$ by $g$, and by $0$ unless $g\mid j-j'$). Also Lean-checked there: the passage from (2) to (3), $2\sum_{X<Y}g\sum_r n_Xn_Y\le N(k-1)(L+p-2)$ when the labels are distinct modulo $p$ (`two_mul_sum_rows_le`, from `holes_summand_le` and `two_mul_sum_min_le`), and (2) for full rows with the exact summand $L^2+v(g-v)$ (`exists_sidon_subset_of_full_int_rows`).

**Without the prime number theorem.** Write $\theta(x)=\sum_{p\le x}\log p$. Chebyshev's bounds $\theta(x)\le x\log4$ and $\theta(x)\ge(x-1)\log2-\log(x+2)-2\sqrt x\log x$ give, for $Q_1\ge1$ and $\mu\ge1$,
$$
 \theta(\mu Q_1)-\theta(Q_1)\ \ge\ (\mu-2)Q_1\log2-\log2-\log(\mu Q_1+2)-2\sqrt{\mu Q_1}\log(\mu Q_1),
$$
which is $((\mu-2)\log2-o(1))Q_1$ for fixed $\mu>2$. Dividing (5) for the primes of $(Q_1,\mu Q_1]$ by the sum of their weights $\log q$, some prime $q$ in this window loses at most $\binom k2\log D/(\theta(\mu Q_1)-\theta(Q_1))$ rows. Take $Q_1=\lambda_0\sqrt{kL}$ with $\lambda_0$ fixed and $\lambda_0^2k>1$, and suppose $k=o(L)$ and $k\log D=o(\sqrt{kL})$. Then $L\le q(q-1)$ eventually, $o(k)$ rows are lost, and (3) on the remaining rows gives, with $q=\lambda\sqrt{kL}$,
$$
 \frac{s(A)}{\sqrt N}\ \ge\ \sqrt\sigma\,f(\lambda)-o(1),\qquad f(\lambda)=\frac1\lambda\left(1-\frac1{2\lambda^2}\right),\qquad \lambda_0<\lambda\le\mu\lambda_0 .
$$
Since $f'(\lambda)=(3-2\lambda^2)/(2\lambda^4)$, $f$ increases up to $\lambda^2=3/2$ and decreases afterwards, so on an interval its minimum is at an endpoint. For $\lambda_0^2=7/8$ one has $f(\lambda_0)=f(2\lambda_0)=3/(7\lambda_0)=6\sqrt{14}/49$. Letting $\mu\downarrow2$ slowly, for $k\ge2$ rows,
$$
 \frac{s(A)}{\sqrt N}\ \ge\ \frac{6\sqrt{14}}{49}\sqrt\sigma-o(1),\qquad \frac{6\sqrt{14}}{49}=0.4581\ldots                    \tag{4$'$}
$$
This uses no input beyond Chebyshev's bounds. It is weaker than (4), whose coefficient is $c_0\sqrt{2\sigma}=0.5443\ldots\sqrt\sigma$, and it exceeds $c_0$ exactly when $\sigma>343/486=0.7057\ldots$ (compare $\sigma>1/2$ for (4)); for full rows the gain is $6\sqrt{14}/49-c_0=0.0732\ldots$.

**Lean status of (4$'$).** Lean-checked in [`ErdosSwarm/Erdos530RowChebyshev.lean`](../../../ErdosSwarm/Erdos530RowChebyshev.lean), with no unproved input: the displayed lower bound for $\theta(\mu Q_1)-\theta(Q_1)$ (`theta_sub_theta_ge`, from Mathlib's `Chebyshev.theta_ge'` and `Chebyshev.theta_le_log4_mul_x`); the prime of a finite set $Q$ losing $\ell$ rows with $\ell\sum_{q\in Q}\log q\le\binom k2\log D$ (`exists_prime_lost_rows_mul_sum_log_le`); and the finite inequality: for $Q_1\ge1$, $L\le Q_1(Q_1-1)$ and $\theta(Q_1)<\theta(Q_2)$ some prime $Q_1<q\le Q_2$ and some $\ell$ with $\ell(\theta(Q_2)-\theta(Q_1))\le\binom k2\log D$ satisfy $2q(q-1)(N-\ell L)\le2q^2(q-1)|S|+N(k-1)(L+q-2)$ for a Sidon subset $S$ (`exists_prime_sidon_subset_of_int_rows_theta`; `exists_prime_sidon_subset_of_int_rows_chebyshev` has $Q_2=\mu Q_1$ and the explicit bound in place of the difference of $\theta$). Instance (`exists_prime_sidon_subset_of_hundred_int_rows`): at most 100 integer row labels with differences at most $10^9$ and $L\le10^{11}$ lose no row at some prime $10^6<q\le3\cdot10^6$, since the explicit bound is at least $600000$ there (`window_weight_example`). The asymptotic evaluation is Lean-checked in [`ErdosSwarm/Erdos530RowAsymptotic.lean`](../../../ErdosSwarm/Erdos530RowAsymptotic.lean), for sequences of sets with integer row labels: `eventually_sidon_rows_chebyshev` is (4$'$) with no unproved input (hypotheses: $k\ge2$ eventually, $kL\to\infty$, $k/L\to0$, $k\log D/\sqrt{kL}\to0$, $N\ge\sigma kL$ eventually; conclusion: for every $c<\frac{6\sqrt{14}}{49}\sqrt\sigma$, eventually a Sidon subset of size at least $c\sqrt N$). It follows from `eventually_theta_window` ($\theta(\mu y)-\theta(y)\ge\frac{(\mu-2)\log2}2y$ for large $y$, $\mu>2$), the general statement `eventually_sidon_rows_of_window` for a window $(\lambda_0\sqrt{kL},\mu\lambda_0\sqrt{kL}]$ carrying prime weight at least $ey$, and the monotonicity of $f$ (`rowCoeff_le_of_sq_le`, `rowCoeff_le_of_le_sq`, `min_rowCoeff_le`; $f(\sqrt{14}/4)=f(\sqrt{14}/2)=6\sqrt{14}/49$). The same general statement gives the asymptotic (4) itself, for integer labels, conditionally: `eventually_sidon_rows_of_short_windows` assumes `hprimes`, that for every $\mu>1$ the primes of $(y,\mu y]$ have weight at least $e_\mu y$ for large $y$ (a consequence of the prime number theorem, which is not proved in this repository), needs only $k\ge1$ eventually, and concludes $s(A)\ge c\sqrt N$ eventually for every $c<\frac{2\sqrt6}9\sqrt\sigma=c_0\sqrt{2\sigma}$. Not Lean-checked: that hypothesis on primes in short windows, and the integer model for real labels.

## 3. Deterministic examples at every middle exponent

**Corollary 3.** Take $X=\{1^2,\ldots,k^2\}$, $A=2L X+\{0,\ldots,L-1\}$, and $L=\lceil k^a\rceil$ for fixed $a>1$. Then
$$
 E(A)=N^{3-1/(1+a)+o(1)},\qquad
 s(A)\ge\left(\frac{4}{3\sqrt3}-o(1)\right)\sqrt N.                       \tag{6}
$$
For arbitrary holes of density $\sigma\ge\sigma_0>1/2$ in these rows, (4) still gives a gain. Square labels have nontrivial sum relations, for example $1^2+8^2=4^2+7^2$.

**Proof.** For any integer $X$ the absence of carries gives
$$
 E(2LX+[0,L))=E(X)\frac{2L^3+L}{3},\qquad
 |(2LX+[0,L))-(2LX+[0,L))|=|X-X|(2L-1),                                 \tag{7}
$$
where intervals denote their integer points. Indeed the energy factors into the two coordinate counts. Summing squares of the triangular difference multiplicities gives the displayed interval energy. The bands of offsets of radius $L-1$ around distinct $2L(x-y)$ are disjoint.

For squares, a positive difference $u^2-v^2$ is the product of the positive integers $u-v,u+v$, each at most $2k$. This pair determines $u,v$. Among positive factors at most $K=2k$, the number of solutions of $bc=b'c'$ is at most $2K^2\sum_{h\le K}1/h$. In fact, if $b/b'=r/s$ in lowest terms, the common multiplier in $(b,b')$ and that in $(c,c')$ each have at most $K/\max(r,s)$ choices. At most $2h$ reduced pairs have maximum $h$. Counting both signs and the zero difference gives $k^2\le E(X)\le k^2(1+16\sum_{h\le2k}1/h)$. Equation (7) proves the exponent. For the binary labels in Theorem 1, $E(X)=2k^2-k$ by uniqueness of the nonzero ordered differences, giving the stated $(4/3+o(1))N^{8/3}$ at $L=k^2$.

For full square rows take the integer $v=\lfloor3L/(4k)\rfloor$ and project $(i^2,j)\mapsto v(i^2-1)+j$. The image lies in $[0,H)$ for $H=v(k^2-1)+L\sim3N/4$. The intervals have common length and ordered starts, so their union size is
$$
 U=L+\sum_{i=1}^{k-1}\min\{L,v(2i+1)\}.
$$
Dividing by $N$ gives a Riemann sum with limit $\int_0^1\min(1,3z/2)\,dz=2/3$. Take a prime $q\sim\sqrt H$ with $q(q-1)\ge H$. Reduction modulo $q(q-1)$ preserves all these distinct integer images. A translate hits at least $U/q$ of them and one preimage per hit is Sidon. This gives (6). For the claim with holes, primes $q\sim\sqrt{3kL/2}$ eventually exceed $2k$, so distinct squares are distinct modulo $q$. Apply (3) directly.

At $k=100, L=10^4$, (2) with $q=1223$ guarantees 547 points on the full square rows. The integer projection gives $H=759925$, $U=676600$, and $q=877$, guaranteeing 772. The checker pulls back a 772-point translate and tests every pair sum.

## 4. A test for general inputs over a prime field

For a finite subset $B$ of the input and an odd prime $p$, form the vector space $V_p(B)$ over $\mathbb F_p$ on symbols $e_b$, modulo the span of $e_a+e_b-e_c-e_d$ for every true equality $a+b=c+d$ in $B$. Let $d_p(B)$ be the number of distinct images of the symbols. A vector-valued sum-preserving map on $B$ factors through this space by linear extension, so any explicit map gives a lower bound on $d_p(B)$.

Equation (8) follows from Proposition 7.2 of the October report by restricting to representatives of $h$ distinct classes. A relation among these representatives is also a relation in $B$, so classes distinct in $V_p(B)$ remain distinct in the relation space of the restriction. The report also gives the threshold $\rho>1/2$ at the optimized prime scale. [October report, Proposition 7.2 and the restriction argument](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L752-L831)

**Theorem 4.** For any $B\subseteq A$ and any integer $0\le h\le d_p(B)$,
$$
                 s(A)\ge\frac1p\left(h-\frac{\binom h2}{p^2}\right).       \tag{8}
$$
In particular fix $1/2<\rho\le1$. If at primes $p\sim\sqrt{3\rho N/2}$ some restrictions $B\subseteq A$ satisfy $d_p(B)\ge (\rho-o(1))N$, then $s(A)/\sqrt N\ge c_0\sqrt{2\rho}-o(1)$. This includes sets with $(\rho-o(1))N$ distinct vectors modulo $p$ in an integer coordinate system that preserves their sums.

**Proof.** Choose one representative of each of $h$ distinct symbol images. Pick a uniformly random linear map $V_p(B)\to\mathbb F_p^2$. Each nonzero difference maps to zero with probability $1/p^2$, by extending that vector to a basis. The expected number of occupied vectors is at least $h-\binom h2/p^2$. The parabola $\{(r,r^2):r\in\mathbb F_p\}$ is Sidon. The sum and sum of squares determine the product of the two arguments since $p$ is odd, and the quadratic with that sum and product recovers the unordered pair. Its $p$ vertical translates partition the plane. Some translate hits at least a $1/p$ fraction of the occupied vectors. Selecting one preimage per hit proves (8), including for repeated summands. For the asymptotic choose $h=\min(d_p(B),\lfloor\rho N\rfloor)\sim\rho N$ and substitute.

**Lean status of Theorem 4.** For a finite field $F$ of odd characteristic and $q=|F|$, `exists_sidon_subset_of_classCount` gives a Sidon $S\subseteq B$ with $q^2h\le q^3|S|+\binom h2$ for every $h\le d_F(B)$. For an odd prime $p$ and finite real sets $B\subseteq A$, `exists_sidon_subset_real_of_classCount` gives (8) as written. Lean identifies $d_F(B)$ with the number of distinct symbols in $V_F(B)$ and checks the unique linear factorization of sum-preserving maps. Applying this factorization to an inclusion $C\subseteq B$ gives `symbol_eq_of_subset`. Thus symbols distinct in $B$ remain distinct upon restriction to $C$ whenever both points belong to $C$. [Erdos530SymbolSpace.lean](../../../ErdosSwarm/Erdos530SymbolSpace.lean)

The proof applies `exists_sidon_subset_of_modular_classes` to the symbol map. That theorem uses `exists_plane_projection` and `parabola_isSidon`. [Erdos530PrimeField.lean](../../../ErdosSwarm/Erdos530PrimeField.lean) · [Erdos530Projection.lean](../../../ErdosSwarm/Erdos530Projection.lean) · [Erdos530Parabola.lean](../../../ErdosSwarm/Erdos530Parabola.lean)

Lean also checks the conditional asymptotic bounds. For a given sequence of odd primes with $p/\sqrt N\to t>0$, if $d_p(B)/N\ge\rho-o(1)$ on restrictions $B\subseteq A$, `eventually_exists_sidon_of_class_density` gives a Sidon subset of $A$ of size at least $c\sqrt N$ eventually for each $c<\rho/t-\rho^2/(2t^3)$. Taking $t=\sqrt{3\rho/2}$ gives the coefficient $c_0\sqrt{2\rho}$ (`eventually_exists_sidon_at_optimal_scale`). Taking $t=\sqrt{3/4}$ and $\rho=1/2+\epsilon$ gives $c_0(1+\epsilon-2\epsilon^2)$ (`eventually_exists_sidon_at_fixed_scale`). Deriving a restriction of sufficient class density or a qualifying row model from popular differences remains open in t-6d127193c0. [Erdos530SymbolAsymptotic.lean](../../../ErdosSwarm/Erdos530SymbolAsymptotic.lean)

For the box-model corollary of Proposition 7.2 in the October report, suppose an injective sum-preserving map labels $B$ by integer vectors and every coordinate has diameter strictly less than $p$. Then `classCount_eq_card_of_int_box` gives $d_p(B)=|B|$. At an odd prime, `exists_sidon_subset_of_int_box` gives (8) with $h=|B|$. The report's uniform asymptotic corollary for boxes of width $K\le(\sqrt{3/2}-\eta)\sqrt{|B|}$, with fixed $\eta>0$, uses a paper proof to choose the primes. [Erdos530BoxModel.lean](../../../ErdosSwarm/Erdos530BoxModel.lean) · [October report, box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L796-L812)

**A necessary condition at a single scale.** Fix any primes $p\sim\sqrt{3N/4}$. If some restriction has $d_p(B)\ge(1/2+\epsilon-o(1))N$, for fixed $0<\epsilon\le1/4$, then
$$
 \frac{s(A)}{\sqrt N}\ge c_0(1+\epsilon-2\epsilon^2)-o(1).
$$
Indeed, put $h\sim(1/2+\epsilon)N$ in (8). Consequently every sequence approaching $c_0$ must have $\max_{B\subseteq A}d_p(B)\le(1/2+o(1))N$ at this scale. Moreover every sum-preserving map of any restriction into $\mathbb F_p^2$ on that sequence has at most $(1/3+o(1))N$ distinct values, since the vertical translates alone give $s(A)\ge |\operatorname{image}|/p$.

## 5. Interpolating the two energy bounds on the original input

**Theorem 5.** Choose disjoint parts $T_i\subseteq A$. Let $P_*$ count increasing three-term progressions contained in one of the parts. Choose an arbitrary family $\mathcal P$ of unordered pairs of points of $A$, with no chosen pair lying wholly in a single $T_i$. Write $u_d$ for the number of chosen pairs of positive gap $d$, $M=|\mathcal P|$, $U=\sum_d u_d^2$, and $R=\binom N2$. For a cyclic Sidon set of size $b\ge1$ modulo $m\ge1$, put $w_b(u)=\min(1/3,b/(b+u-1))$ for $u\ge1$. Then
$$
 s(A)\ge b\left[\frac N{2m}-\frac R{4m^2}
       +\frac{P_*}{8m^2}
       +\frac1{4m^2}\sum_{d:u_d>0}u_d w_b(u_d)\right].                  \tag{9}
$$
In particular, suppose $P_*/N^2\ge\delta-o(1)$, $M/R\ge\rho-o(1)$ for fixed $\rho>0$, and $U/M\le(C+o(1))\sqrt N$. At $m\sim3N/4$ this gives
$$
 \frac{s(A)}{\sqrt N}\ge c_0+\frac{\delta}{3\sqrt3}
                           +\frac{\rho}{9\sqrt3+6C}-o(1).                 \tag{10}
$$
The baseline uses all $N$ inputs. Pair multiplicities in the bonus are measured only in the chosen family. Theorem 5 combines the progression surplus of Theorem 5.3 and the fibre-matching idea of Proposition 9.1 in the October report. Here disjoint pair counts allow both gains in one estimate, including the low-energy-core bound (11). [October report, Theorem 5.3](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L470-L544) · [Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1275-L1335)

**Proof.** Use the accepted integer model preserving order, sums and difference multiplicities. For independent uniform circle variables $\theta,\phi$, label $a$ by $j$ when $a\theta+\phi\bmod1$ lies in $j/m+[0,1/(2m))$. The accepted torus calculations give retention probability $1/2$, probability $1/(4m)$ that a prescribed pair shares a retained label, and $1/(8m)$ that a prescribed progression shares one. Equal sums of retained points give equal sums of labels modulo $m$. [Pair and progression probabilities](../lower-small-doubling/NOTES.md#1-a-finite-improvement-from-three-term-progressions) · [Integer model and lifting](../lower-low-energy/differences.md#a-finite-bound-from-the-difference-multiplicities)

In a fibre of size $k$, put $G(0)=0$ and $G(k)=\binom{k-1}{2}$ for $k\ge1$. The occupancy indicator is $k-\binom k2+G(k)$. Write $a_i$ for its intersection sizes with $T_i$. The internal progressions in this fibre use distinct nonconsecutive endpoint pairs in the increasing lists of the respective intersections, so $\sum_i G(a_i)$ pays for all of them. For $k\ge3$,
$$
 G(k)-\sum_iG(a_i)\ \ge\ \frac13\left[\binom k2-\sum_i\binom{a_i}{2}\right].
$$
Indeed $G(k)/\binom k2=(k-2)/k$ is increasing for $k\ge2$ and is at least $1/3$ at $k\ge3$. Sizes zero and one contribute zero on both sides of the comparison. Thus after the progression charges, $G(k)$ still pays weight $w_b(u_d)$ for each chosen pair in a fibre of size at least three.

For fixed phases let $c_d$ count chosen gap-$d$ pairs in common retained labels, and let $n_d$ count such pairs in fibres of size exactly two. Select a uniform translate of the cyclic Sidon set and one point from each selected occupied label. In the selected size-two fibres eligible for a fixed gap, take one extra point if any such fibre was selected. The resulting set is Sidon because an equality first matches the unordered labels, and a nontrivial exchange between two different doubled fibres would require their gaps to coincide. Within a single fibre two distinct real numbers are Sidon. For $n=n_d>0$, the number $Z$ of its selected labels has $\mathbb E Z=bn/m$ and $\mathbb E Z^2\le (bn+n(n-1))/m$, since two distinct labels occur together in at most one translate. Cauchy–Schwarz gives $\Pr(Z>0)\ge (b/m)n\,b/(b+n-1)\ge(b/m)n w_b(u_d)$, using $n_d\le u_d$. For $n=0$ the last lower bound is zero. [Translate estimate (3) and distinct-gap lift](../lower-low-energy/differences.md#a-finite-bound-from-the-difference-multiplicities)

The expected number of selected occupied labels is $b/m$ times the expected occupancy. The first two terms of its fibre identity contribute $N/2-R/(4m)$ before the translate. The internal progressions contribute $P_*/(8m)$. The fibre surplus pays for the $c_d-n_d$ terms, and the extra points pay for the $n_d$ terms after the translate. Now $\mathbb E c_d=u_d/(4m)$, proving (9). For $M>0$, weighted Cauchy–Schwarz and $w_b(u)\ge[3+(u-1)/b]^{-1}$ give
$$
 \sum_{d:u_d>0}u_d w_b(u_d)\ge \frac{M}{3+(U/M-1)/b}.
$$
Substitute $m=q(q-1)\sim3N/4$, $b=q-1\sim\sqrt{3N}/2$ in (9) to get (10).

**A low-energy core suffices, with arbitrary energy outside it.** If $B\subseteq A$ has $|B|\ge\alpha N$ and $E(B)\le C|B|^{5/2}$, then
$$
 \frac{s(A)}{\sqrt N}\ge c_0+
     \frac{\alpha^2}{9\sqrt3+6C\sqrt\alpha}-o_{\alpha,C}(1).           \tag{11}
$$
Take $\mathcal P=\binom B2$. With $x=|B|/N$, we have $M/R=x^2+o(1)$ and $2U=E(B)-|B|^2$, so $U/M\le(C\sqrt{x}+o(1))\sqrt N$. In the finite bound the errors are uniform for $\alpha\le x\le1$, and $x^2/(9\sqrt3+6C\sqrt{x})$ is increasing. One may count all progressions in $A\setminus B$ as well. At $N=10^6$, a core of size 250,000 with $C=10$ gives 387 Sidon points using $q=863$ in the finite bound, compared with Park's 385 at that prime. A second application uses all cross pairs of disjoint sets $B,D$ of positive density. If their mixed energy $\sum_t\#\{(b,d)\in B\times D:d-b=t\}^2$ is $O(N^{5/2})$, then $M=|B||D|$ and $U$ is at most twice that energy by grouping the two signs. Thus (10) applies even if both internal energies exceed the low-energy cutoff.

For example, take the positive integer set $T=A_k$ of Theorem 1 and form $T\cup\sqrt2\,T$. Rational independence gives $E(T\cup\sqrt2 T)=2E(T)+4|T|^2$ because each mixed sum is distinct and has two orderings, and the pure sums lie on their respective rational axes. The absolute mixed gaps are all distinct for the same reason. They account for half the pairs asymptotically, giving limiting gain at least $1/(18\sqrt3)$ in (9). Every positive-density subset has a positive-density intersection with one copy of $T$, whose energy exceeds the low-energy cutoff by Proposition 6 below. This exhibits a gain from cross pairs even in the absence of a positive-density low-energy core.

**Scope of pair decompositions.** The existence of a family with $M\ge\rho R$ and $U/M\le C\sqrt N$ is equivalent, up to constants, to a positive fraction of all pairs having global multiplicity $O(\sqrt N)$. Indeed the gaps of global multiplicity greater than $K\sqrt N$ number at most $R/(K\sqrt N)$. By Cauchy–Schwarz at most $\sqrt{UR/(K\sqrt N)}\le M\sqrt{C/(K\rho)}$ chosen pairs have one of these gaps. Set $K=4C/\rho$ to leave at least $M/2$ globally light pairs. Conversely, choosing just the pairs from globally light gaps gives $U/M\le K\sqrt N$. Hence in *every* sequence approaching $c_0$, each fixed positive-density family of pairs must have $U/(M\sqrt N)\to\infty$, uniformly over its choice. This follows either from (10) or from the accepted light-gap corollary. [Global light-gap criterion](../lower-low-energy/differences.md#energy-and-a-positive-proportion-of-pairs)

## 6. What a decomposition would still need to prove

**Proposition 6.** Suppose $E(A)=o(N^3)$ and $D_A=|A-A|=o(N^{3/2})$. Every $B\subseteq A$ of at least $\alpha N$ points, for fixed $\alpha>0$, satisfies
$$
 \frac{E(B)}{|B|^{5/2}}\longrightarrow\infty,\qquad
 \frac{E(B)}{|B|^3}\longrightarrow0,\qquad
 \frac{|B+B|}{|B|}\longrightarrow\infty .                              \tag{12}
$$
The conclusions are uniform over these restrictions. In particular a bounded number of pieces, each of bounded doubling or of energy at most $C|B|^{5/2}$ for fixed $C$, cannot cover a positive fraction of these inputs.

**Proof.** Cauchy–Schwarz on ordered difference representations gives $E(B)\ge |B|^4/D_A$, while $E(B)\le E(A)$. On sums it gives $|B+B|\ge |B|^4/E(B)$. More quantitatively the two types of pieces just described have sizes at most $(K E(A))^{1/3}$ for doubling at most $K$, and $(C D_A)^{2/3}$ for the energy bound. Both are $o(N)$.

The progression and light-difference refinements of the endpoint proofs also vanish on these restrictions. Writing $P(B)$ for the number of increasing three-term progressions, $|B|+2P(B)\le\sqrt{|B|E(B)}$ by summing pair-sum multiplicities at twice each element. At most $K\sqrt{|B|}D_A=o(|B|^2)$ unordered pairs have a gap of multiplicity at most $K\sqrt{|B|}$. The expected extra representatives in the accepted torus lift are at most $D_A/m=o(\sqrt{|B|})$ at $m\asymp|B|$, even allowing choices after seeing the phases. These statements concern pieces with their original additive relations. The lower bounds in §§1–4 also use images in which new equalities are permitted. [Positive-energy theorem, §3](../lower-small-doubling/NOTES.md#3-sets-with-large-additive-energy) · [Finite gap bound, Corollary 3 and (6)](../lower-low-energy/differences.md)

**Exact limit of the combined estimate.** More generally, suppose $E(A)=o(N^3)$ and, for each fixed $K>0$, the fraction of all pairs with global gap multiplicity at most $K\sqrt N$ tends to zero. Then the **supremum of the right side of (9)**, taken over all restrictions of the input, parts, pair families, cyclic moduli and Sidon templates, is $(c_0+o(1))\sqrt N$. Conversely a positive fraction of globally light pairs gives a fixed gain by (10). A positive fraction along a subsequence gives a gain on that subsequence.

To see the upper bound, write $n$ for the restriction size, $R_n=\binom n2$, and retain $b,m$ for the template. Its nonzero ordered differences are distinct, so $b\le1+\sqrt m$. The weighted sum in (9) is at most $R_n/3$, and $P_*\le R_n$ by counting endpoints. Thus the bracket is bounded above by $n/(2m)-R_n/(24m^2)$. A positive value at $n\ge2$ requires $m>R_n/(12n)$, giving a uniform $O(1+\sqrt n)$ bound after multiplication by $b$. Restrictions of size $o(N)$ contribute $o(\sqrt N)$, as do choices with $m/n\to\infty$.

It remains, on subsequences, to take $n\asymp N$ and $m/n\to c\in(0,\infty)$. Here $P_*\le P(A)=o(N^2)$. The globally light gaps contribute $o_K(N^2)$ to the weighted sum. Each other gap contributes at most $b$, since $u w_b(u)\le b$ for $u\ge1$. There are at most $R/(K\sqrt N)$ such gaps. The contribution is $O(N^2/K)$, uniformly over the chosen pairs. Sending $K\to\infty$ leaves $o(N^2)$ in total. The normalized right side, divided by $\sqrt n$, is consequently bounded above in the limit by the positive part of $1/(2\sqrt c)-1/(8c^{3/2})$, whose maximum is $c_0$ at $c=3/4$. Ruzsa's templates at this scale on the full input attain the matching asymptotic baseline. In particular the hypothesis holds in Proposition 6, since globally light pairs number at most $K\sqrt N D_A$. This proves an obstruction to the combined estimate itself, including all its parameter choices.

Every full product in (7) with $k=o(L)$ and $E(X)=o(k^3)$ satisfies Proposition 6, since $|X-X|\le k^2$. This includes Corollary 3 at every middle exponent. At $L=k^2$ in Theorem 1, both piece-size bounds are $O_{C,K}(N^{8/9})$. Thus a split into a structured piece and a low-energy remainder already fails on the motivating input, even though its Sidon coefficient tends to one.

**Deleting one point.** For every prime $p$, let $B=\{2pi+j:0\le i,j<p\}$ and $A=B\cup\{p\}$. Lean proves $|A|=p^2+1$, $d_p(A)=p$ and $d_p(B)=|B|=p^2$. Thus deleting one point can increase the class count by a factor of $p$. On $B$ the offset sum is below $2p$, so both coordinates preserve equal pair sums. On $A$ the interval $[0,p]$ fixes the value of a sum-preserving map at $p$, and $p+p=2p+0$ fixes its step between rows. Every such map into an abelian group is therefore affine in the integer argument. The grid has high additive energy, since $|B+B|\le(2p-1)^2<4|B|$ gives $E(B)>|B|^3/4$ by Cauchy–Schwarz. The structural implication in the middle range remains open. [Lean proof](../../../ErdosSwarm/Erdos530ClassCountExample.lean) · [October report, modular criterion and related construction with several added points, §7](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L763-L915)

**An example where passing to a restriction matters.** For integer $r\to\infty$, form the numbers with $r$ base-16 digits in $\{0,\ldots,7\}$ and take a most frequent level of the sum of squared digits. Denote this set by $B$, and write $n=|B|$. Then $8^r/(49r+1)\le n\le8^r$. Equal pair sums give coordinatewise equal sums of digits, since each digit sum is at most 14. Thus all digit vectors stay distinct modulo every prime $p>7$ and (8) gives $s(B)\ge(c_0\sqrt2-o(1))\sqrt n$. The level is progression-free because two vectors whose midpoint lies on the same squared-norm sphere have squared distance zero.

Put $H=4^r$ and add the two sets $G=\{0,\ldots,H\}\cup H\{0,\ldots,H\}$, obtaining $A=B\cup G$ with $N\sim n$. This use of additive constraints follows the digit example in the accepted small-doubling note. Every sum-preserving map from the **whole** $A$ to any abelian group is affine on the integer argument. The equalities $j+0=(j-1)+1$ fix the map on $[0,H]$, and the corresponding step-$H$ equalities fix it on the multiples of $H$. For each remaining input $x=tH+u$ with $0\le u<H$, use $x+0=tH+u$ with both summands on the right in $G$. In particular $d_p(A)\le p$, whereas $d_p(B)=n$ for $p>7$. [Small-doubling note, Example 5](../lower-small-doubling/NOTES.md#5-what-remains-for-large-doubling)

For $H\ge1$, let $C\subseteq[0,H^2]\cap\mathbb N$ be any finite set containing $G$. Lean proves that every sum-preserving map from $C$ to an abelian group is affine and that $d_p(C)=|C\bmod p|\le p$ for every prime $p$. When $p\le H+1$, the interval $[0,H]$ supplies all $p$ residues. [Lean proof for the scaffolding](../../../ErdosSwarm/Erdos530Scaffolding.lean)

Lean constructs the base-16 digit levels from Mathlib’s Behrend spheres. It proves the size bounds for a most frequent level, containment in $[0,16^r)=[0,H^2)$, and the absence of nonconstant three-term progressions on each level. For every subset $S$ of the digit box, its digit coordinates give $d_p(S)=|S|$ at every prime $p>7$, as in the October report’s box-model corollary. For example, the three-digit level with squared sum $41$ has $15$ classes modulo $11$. Lean checks that adjoining the two progressions for $H=64$ reduces this to $11$. Lean also proves the finite energy estimates used below, with Mathlib’s count of ordered quadruples: the whole digit box has $E(D_r)=344^r$ exactly, so every subset has energy at most $344^r$, and $E(B\cup G)\le E(B)+4|G|\,|B\cup G|^2$ for arbitrary finite $B$ and $G$, which may overlap. The asymptotic Sidon bound for this example and the limits drawn from the energy estimates have paper proofs. The structural implication for arbitrary sets in the middle range remains open. [Lean proof for the digit levels](../../../ErdosSwarm/Erdos530DigitLevel.lean) · [Lean proof for the energy](../../../ErdosSwarm/Erdos530DigitEnergy.lean) · [October report, box models](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L795-L820)

Both sets meet (12). Their differences lie in $[-16^r,16^r]$, of size $N^{4/3+o(1)}$. The energy of the entire digit box is $344^r$ by the one-digit triangular count in (7), so $E(B)/n^3\to0$. At most $4|G|N^2=o(N^3)$ ordered equalities in $A$ involve an added point, by specifying its slot and two other entries. Moreover any eight consecutive sites of any nonconstant arithmetic progression contain at most four points of $B$. This finite bound follows by checking the $\binom85$ five-site subsets for three indices in progression, as in the checker. Hence $k$ progressions of length $L$ contain at most $k(L/2+4)+|G|$ points of $A$. A positive fraction of $A$ cannot occupy a fixed density above one half in such actual rows when $L\to\infty$. In this example the prime-field test on the restriction supplies the gain.

For progressions in $\mathbb N$ with positive integer steps, Lean proves the finite bound $k\,r_3(L)+|G|$ for any three-AP-free $B$, where $r_3(L)$ is the largest size of a three-AP-free subset of $\{0,\ldots,L-1\}$. The progressions may overlap and have different steps. Lean checks $r_3(8)=4$ and uses subadditivity to bound each row by $4\lfloor L/8\rfloor+\min(4,L\bmod 8)$. Adding $|G|$ once gives the stated estimate for $B\cup G$. [Lean proof for progression occupancy](../../../ErdosSwarm/Erdos530Progression.lean)

Roth’s theorem gives $r_3(L)=o(L)$. Consequently, for each $\varepsilon>0$ and all sufficiently large $L$, the union of the rows contains at most $\varepsilon kL+|G|$ points of $B\cup G$. The threshold depends only on $\varepsilon$. [Mathlib’s Roth theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/Corner/Roth.lean#L192-L203)

**Remaining implication.** The two accepted endpoint theorems force any sequence approaching $c_0$ into the middle range. For every fixed $C$ the low-energy theorem rules out $E(A)\le CN^{5/2}$ along a subsequence, and for every fixed $\eta>0$ the high-energy theorem rules out $E(A)\ge\eta N^3$. The single-scale condition in §4 adds a restriction on *every* subset of a putative extremizer. To exclude such sequences it would suffice to find a fixed $0<\epsilon\le1/4$ and, on each remaining sequence, a subsequence with either $d_p(B)\ge(1/2+\epsilon)N$ for some $B$ and $p\sim\sqrt{3N/4}$, or a row model meeting (4) with $\alpha\sigma\ge1/2+\epsilon$. The two limiting gains would be $c_0(\epsilon-2\epsilon^2)$ and $c_0(\sqrt{1+2\epsilon}-1)$, respectively. The missing step is to obtain either form of structure, or another positive gain, from the middle-range hypotheses alone. Equation (12) explains the obstacle to using bounded-doubling and low-energy pieces in their original coordinates. Even for arbitrary full rows with $k=o(L)$ but $L=O(k^3)$, our unrestricted model-diameter bound does not guarantee the prime in (5). [Accepted bounds at the two ends](../lower-low-energy/differences.md#energy-and-a-positive-proportion-of-pairs) · [Typical sparse samples, Corollary 3](../lower-low-energy-random/NOTES.md)

## Reproduction and sources

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy/check.py
~~~

The standard-library checker imports the accepted energy, Sidon and Ruzsa routines. It tests (1) on 1,807 Sidon subsets, checks the exact collision count (2) on all 5,648 row subsets in five finite boxes, and tests every one of the 575,552 lifted choices for equal pair sums. It enumerates 2,118 linear maps and their 10,104 parabola lifts for (8). For (9), it checks 515 choices of the pair family by integrating over 9,288 phase cells with exact rational areas. It recomputes the 387-point guarantee in (11), the maximum of the baseline in §6, the prime and energy counts in (5) and (7), both million-point constructions, the eight-site bound and the rank of the affine constraints on a small digit instance.

The literature comparison uses the October report for the universal bound, modular separation and the fixed-row comparison, Park for Ruzsa averaging, Bailleul–Riblet for Freiman compression, and Phal–Gemini for the interval window method. The new estimates are on paper. The finite calculations are reproducible in Python. A broader literature and priority check was unavailable offline. [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
