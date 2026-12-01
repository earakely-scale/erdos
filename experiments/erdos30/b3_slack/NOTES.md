# Erdős #30 B3 — slack in the smoothing bound

The dense algebraic families have variance consistent with \(N^{3/4}\) growth over the sampled sizes. Their largest full-period instances use approximately 97% of the differences through \(H/2\), with a visible missing-difference term at the scale relevant to the bound. The Erdős–Turán family has smaller variance and misses more than half of those differences. Small optimal rulers generally have lower relative variance and much better short-difference coverage.

The joint capacity of two endpoint bands excludes the exact ramp equality profile in 150 of 154 numerical cases. An arithmetic argument shows that any sequence approaching the ramp bound must use many pairs of complementary differences near its endpoints. This gives a contribution to the missing-difference term when testing cyclic constructions. For unrestricted integer Sidon sets the feasibility of the required difference pattern remains open.

## Reproduction

From this directory, with Python 3 and NumPy installed, run

```sh
python3 run.py > /tmp/erdos30-b3-tables.txt
diff -u tables.txt /tmp/erdos30-b3-tables.txt
python3 run.py --csv > /tmp/erdos30-b3.csv
```

Both modes cross-check against direct convolution and correlation and test
rejection of a duplicate difference. Every row checks all positive differences,
all covers, two computations of the covering sum, the energy identity,
the endpoint capacities, and the wrap inequality where applicable. The
checks use integer arithmetic and the ramp projection uses rational
arithmetic. Floating point is used for display and the log-log fits.
The experiment requires no network.

[Tables](tables.txt) include the largest instance for each family and crop,
fits over the six largest primes, all optimal rulers, and endpoint results.
The CSV includes all 308 certificate rows. For each of 12 primes from 11
to 509, the code constructs Singer in \(\mathbb F_{p^3}\) by trace zero,
Bose–Chowla in \(\mathbb F_{p^2}\) from logarithms of \(t+X\), Ruzsa by
CRT, and Erdős–Turán by \(2pi+(i^2\bmod p)\). The full box is
\([0,M-1]\), with \(M\) the construction period. Directed difference
uniqueness modulo \(M\) is checked before cropping. The `trim` crop
deletes the last \(\operatorname{round}(M^{3/4})\) positions and the
`75%` crop keeps the first \(\lfloor 3M/4\rfloor\). Each prime has
one deterministic cut.

The short-ruler search exhausts the diameters from \(\binom{k}{2}\)
upward, using the established optimum for each suffix size as a lower
bound. It proves optimality through 10 marks. The 12-, 13-, and 20-mark
rows use published optimal rulers, with Sidonicity independently checked.
[Golomb ruler table, Table 2.2](https://www.cs.toronto.edu/~apostol/golomb/main.pdf#page=26)

## Certificate conventions

For \(A\subseteq[0,N-1]\) with \(k\) marks, let \(p\) be a nonnegative
kernel of length \(H\) and sum 1. The table \(Q\) has length \(N+H-1\)
and covers if \(\sum_i p_iQ_{x+i}\ge1\) for every \(0\le x<N\).
Write \(a=H\|p\|_2^2\), \(T=\|Q\|_2^2=N-1+bH\),
\(u=p*1_A\), and \(C(d)=\sum_i p_ip_{i+d}\). Then

\[
 c=\langle u,Q\rangle,\qquad
 V=T\|u-(c/T)Q\|_2^2,\qquad
 \Delta=2\sum_{\substack{1\le d<H\\d\notin A-A}} C(d).
\]

Every positive difference is used at most once, so
\(\|u\|_2^2=kC(0)+2\sum_{d>0,\ d\in A-A}C(d)\) and
\(2\sum_{d>0}C(d)=1-C(0)\). This gives
\(c^2+V+T\Delta=T(1+(k-1)a/H)\). The reported normalization
is \(\phi=V/(Tk a/H)\).
[Hou and Zhao](https://arxiv.org/abs/2607.01169) ·
[Akwei, The limit of vector-valued smoothing](https://github.com/johnakwei/Science/blob/main/limit_vector_smoothing.pdf)

Track C spreads each kernel coefficient uniformly over a block of
length \(H/3\). The six given shoulder levels use the same block
length, with the two levels equal to 1 continued across the middle.
Here \(a=1.435555\ldots\) and \(b=0.652066\ldots\). The desired
scale is \(H\approx\sqrt{a/b}\,N^{3/4}\). For small \(N\), \(H\)
is capped to fit a full window between the nonconstant shoulders.

For the decreasing ramp \(2(1-t)\) the computation reflects the
coordinates and uses the increasing kernel \(p_i=(i+1)/P\), where
\(P=H(H+1)/2\). It uses \(H\approx\sqrt2\,N^{3/4}\).
The renewal table below is generated on a fine integer grid, rounded
to denominator \(10^8\), and continued as 1 after \(9H\), where
applicable. The code checks every cover exactly and adds the smallest
uniform grid correction needed for coverage. At the largest sizes
\(c-k\) is about \(10^{-6}\) from grid and tail corrections. The
exact uncut ramp gives \(c=k\).

### Exact uncut ramp table

Let \(p^\leftarrow\) denote the reversed kernel. In the generating
function variable \(z\), take \(U(z)=(z+\cdots+z^H)/H\) and
\(\mu=(H+1)/2\). Then \((1-U)=\mu(1-z)p^\leftarrow\), by
successive coefficient differences. Let \(r(z)=1/(1-U(z))\)
and \(q(z)=\mu p(z)r(z)\). Since
\(p^\leftarrow q=p/(1-z)\), coefficients from index \(H-1\)
onward are 1. Thus \(q_0,\ldots,q_{N+H-2}\) cover with equality.
The geometric prefix sums of \(r\) give
\(q_j=(1+1/H)^{j+1}-1\) for \(j<H\).
Beyond that, \(q_j\) averages the preceding \(H\) entries.

The rolling average converges geometrically in blocks of \(H\), with
a uniform contraction. For \(H\ge8\), every cell in the next block
assigns weight at least \(\lfloor H/2\rfloor/H^2\) to each of
the last \(\lfloor H/4\rfloor\) cells in the old block. The first
\(\lfloor3H/4\rfloor\) new cells get these weights directly.
The later cells get at least that much through the first
\(\lfloor H/2\rfloor\) new cells. The common weights contract
the range by a fixed fraction per block. Covering with equality
forces the limit to be 1, and \(T=N+O(H)\).

The boundary cost follows from the transfer function
\(F(z)=p(z)/p^\leftarrow(z)\). It has unit modulus on the unit
circle because the polynomials are reversals. The denominator
has no zeros on the closed disk, by the formula with \(U\) and
the cancellation at \(z=1\). Applying \(F\) to a string of \(L\)
ones gives the coefficients \(q_j-q_{j-L}\), with \(q_j=0\)
for \(j<0\). Parseval gives squared norm \(L\). Let \(L\) go
to infinity and use geometric convergence to obtain

\[
 \sum_{j\ge0}(q_j^2-1)+\sum_{j\ge0}(1-q_j)^2=0.
\]

It follows that \(\sum(q_j^2-1)=\sum(q_j-1)=-F'(1)=-(H-1)/3\).
The derivative is the difference of kernel means.
Thus the uncut boundary cost is \(b_H=(2H+1)/(3H)\) and
\(a_H=2(2H+1)/(3(H+1))\), giving \(a_Hb_H\to8/9\).
Using \(N+H-1\) exact entries changes \(b_H\) by \(o(1)\)
when \(N/H\to\infty\).

## Required profile and observed slack

At \(H\sim\sqrt2\,N^{3/4}\), expanding the identity shows that a
sequence with \(k=\sqrt N+(2\sqrt2/3+o(1))N^{1/4}\) must have
\(c-k=o(N^{1/4})\), \(V=o(N^{3/4})\), and \(\Delta=o(N^{-1/4})\).
All three losses are nonnegative. In general, at the optimal scale
with surplus coefficient \(\gamma\) the expansion gives
\(\phi\le 2(1-\gamma/\sqrt{ab})+o(1)\). A fixed coefficient above
half the smoothing bound requires \(\phi<1\) for large \(N\).

For the ramp, \(HC(d)\) tends to \(\frac23(1-t)^2(2+t)\) when
\(d/H\to t\), by summing \(\sum_{i=1}^{H-d}i(i+d)/P^2\).
For fixed \(\beta<1\), this is bounded below uniformly on
\(0\le d/H\le\beta\). Only \(o(\sqrt N)\) of the positive
differences \(d\le\beta H\) could be absent near the bound.

The equality projection \(u_*=(k/T)Q\) can be inverted near
the two ends. In the increasing orientation let \(M_j\) count
marks through position \(j<H\). Then \(P(u_j-u_{j-1})=M_j\)
with \(u_{-1}=0\), so the projected left count is
\((k/T)\mu(1+1/H)^j\). In reversed coordinates at the opposite
end, \(Pu_j=H M_j-\sum_{i<j}M_i\). Constant table value 1
there gives the same projected count. Inverting for cumulative
counts uses positive coefficients, so uniform convergence of
the table to 1 suffices for this approximation. The projection
has an atom of mass \(kH/(2T)\) at each end on the \(H\)-scale,
followed on the first unit by the exponential density with the
same prefactor. A band of width \(H/2\) has projected density
\(e^{1/2}\approx1.649\) times \(k/N\). This model has the endpoint
concentration raised by Carter, O’Bryant, and Tao.
[On the diameter and distribution of Sidon sets, §7.2](https://arxiv.org/html/2610.36207v1#S7.SS2)

The largest Singer, Bose, and Ruzsa full-period and trimmed ramp
rows have \(\phi=1.16\)–\(1.32\) and half-window densities at the
ends between 0.97 and 1.35 times the mean. Their six-prime fitted
exponents for \(V\) are 0.70–0.82. The fitted \(\Delta\) slopes
vary more. At the largest prime the full-period ramps give
\(\Delta=0.028\)–\(0.035\), or \(0.63\)–\(0.80\) after multiplying
by \(N^{1/4}\). The trim rows give \(1.30\)–\(2.19\) on this scale.
The 75% crops lose many more short differences. Track C gives
similar variance and difference slack, and \((c-k)/N^{1/4}\)
of roughly 0.006–0.010 in the largest dense full and trim rows.

Erdős–Turán has \(\phi\approx0.41\) in its largest full box,
with \(\Delta\approx0.53\), half-window densities near 1, and
\(k/\sqrt N\approx1/\sqrt2\). Its smaller variance coexists
with a leading-order cardinality deficit. The searched and
published small optimal rulers have ramp \(\phi\) from 0.10 to
0.41, with very small or zero \(\Delta\) at their tested scales.
Their small size and overlapping edge effects limit comparison
with an asymptotic profile. The fitted slopes summarize finite
runs from deterministic cuts.

## An endpoint capacity test

For disjoint endpoint bands of \(J\) integer positions each, let
\(L,R\) count their marks. Within the two bands all positive
differences are distinct and lie in \(\{1,\ldots,J-1\}\), so

\[
 \binom L2+\binom R2\le J-1.
\]

If \(L_0,L_1,R_0,R_1\) are the parity counts, then
\(\sum_{i=0}^1(\binom{L_i}2+\binom{R_i}2)\le\lfloor(J-1)/2\rfloor\)
and \(L_0L_1+R_0R_1\le\lfloor J/2\rfloor\), by counting the
slots of each parity. All three tests pass in every real row.

Take \(J=\max(1,\lfloor H^2/(16N)\rfloor)\). At the bound the
projected count per side is asymptotic to \(H/(2\sqrt N)\),
so the projected pair count is asymptotically four times
the capacity. The experiment obtains the counts by rational
inversion of the verified table and compares the real extension
\(x(x-1)/2\) against the capacity. The rejected rows have both
projected counts at least 1, so using \(c/T\) instead of \(k/T\)
would only increase the violation. The test rejects 150 of
154 projections, including 125 of 127 with \(J>1\). In the
largest dense full boxes it projects about 15 marks per end
into 63 positions, compared with an observed 0 or 1 per end.

This test excludes exact equality at scale \(\sqrt N\). The
endpoint concentration can spread over \(O(\sqrt N)\) and
still appear atomic on the \(N^{3/4}\) smoothing scale. For
the ramp this changes a boundary strip of length \(O(\sqrt N)\)
at a jump and changes the smooth interior of the kernel by
\(O(\sqrt N/H)\) in relative height. The test alone establishes
no main-order improvement to the bound.

### Complementary differences at the smoothing scale

For \(M\ge N\), write \(G=M-N\) and take endpoint bands of
width \(J\) with \(G+2J-1<H\). Each cross-end pair \(x<y\)
gives a complement \(d=M-(y-x)\) in \([G+1,G+2J-1]\).
These complements are distinct. Let \(B\) count those that
also occur as positive differences. Then

\[
 \Delta\ge 2\sum_{\substack{d\text{ a cross-end complement}\\d\notin A-A}} C(d)
 \ge 2\,\min_{G+1\le d\le G+2J-1} C(d)\,(LR-B).
\]

This holds for every integer Sidon set. If directed nonzero
differences are distinct modulo \(M\), a complement cannot
occur because the pair \(y,x\) already has difference \(d\bmod M\),
so \(B=0\). The code verifies the weighted inequality exactly.
The largest-prime full and trim cyclic boxes all have zero
overlap. The wrap contribution shown uses only the cross-end pairs.

For a sequence approaching the ramp bound and any
\(J=\lfloor\eta H\rfloor\) with fixed \(0<\eta<1/4\), both
\(L\) and \(R\) are \(\gg_\eta H/\sqrt N\). Indeed, compare \(u\)
with \((c/T)Q\) over the inner half of either band. The mean
absolute error is at most \(\sqrt{V/(T\lfloor J/2\rfloor)}
=o(N^{-1/2})\). The target mean there is at least a positive
multiple of \(N^{-1/2}\), since \(c\ge k\), \(T\sim N\),
the increasing end has \(q_j\ge(j+1)/H\), and the opposing
end has \(q_j\to1\). Every value of \(u\) in the band is at
most \(2/H\) times the number of marks in that band, proving
the count bound independently of exact projection inversion.

If \(G/H\le1-\epsilon\), choose \(J=\lfloor\epsilon H/8\rfloor\).
Every complement in the interval has \(C(d)\gg_\epsilon 1/H\).
Since \(LR\gg_\epsilon H^2/N\) and \(\Delta=o(N^{-1/4})\),
the wrap inequality forces \(B=LR-o(\sqrt N)\). In particular,
cyclic uniqueness in this range is incompatible with the required
endpoint concentration and missing-difference slack. For cyclic
sets the direct cardinality bound \(k(k-1)\le M-1\) already
forces \((M-N)/H\ge4/3-o(1)\) at the target cardinality. The
complement argument identifies where the slack arises and
requires a specific difference pattern in ordinary integer sets.
