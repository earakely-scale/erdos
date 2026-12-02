# Erdős #530 occupied fibres

The experiment estimates the number of occupied fibres for ten integer
families at 128, 768 and 3,072 points. It uses the compression from the
accepted random-phase argument. The occupancy identity and triple formulas
below are paper proofs. The triple checker uses exact rational arithmetic.
The large-set occupancies are Monte Carlo estimates. [Previous work](../NOTES.md)

## Occupancy as a circular union

Take a finite nonempty set $A\subset\mathbb Z$ of size $n$, an integer
$m\ge1$, and independent uniform $\theta,\eta\in[0,1)$. Retain $a$
when the fractional part of $am\theta+\eta$ is below $1/2$, and put it
in fibre $\lfloor am\theta+\eta\rfloor\bmod m$.
Let $H$ be the number of nonempty fibres and $h=1/(2m)$.
For fixed $\theta$, let $g_1,\ldots,g_n$ be the successive circular gaps
of the points $a\theta\bmod 1$ on the unit circle, with multiplicities.

**Proposition 1.** For every slope,
$$
\mathbb E[H\mid\theta]=m\sum_{j=1}^n\min(g_j,h).
$$

**Proof.** Add an independent uniform integer in $\{0,\ldots,m-1\}$
to $\eta$. This relabels all fibres by the same translation, so $H$
keeps its value. The new phase divided by $m$ is uniform on the unit
circle. For each label $s$, the phases making the fibre occupied form
a union of $n$ length-$h$ circular intervals with start points
$s/m-a\theta$. Reflection preserves the multiset of circular gaps.
The first $\min(g_j,h)$ of each gap is covered by the interval starting
at its left endpoint. The left endpoint is the closest preceding
start point in circular order, so the rest of the gap is uncovered.
Sum these covered lengths, then sum over the $m$ labels. ∎

The exact pair baseline is $n/2-n(n-1)/(8m)$ by the accepted pair
lemma. For any fibre size $k\ge1$,
$1-k+\binom{k}{2}=\binom{k-1}{2}$. Thus the excess over this baseline
is exactly the expected sum of $\binom{k-1}{2}$ across nonempty fibres.
The Poisson reference is $m(1-e^{-n/(2m)})$, obtained by substituting
a Poisson variable of mean $n/(2m)$ for a single fibre size.

**Corollary.** The excess over the pair baseline equals
$$
m\,\mathbb E_\theta\sum_{i=1}^n\sum_{k=2}^{n-1}
       [h-(g_i+\cdots+g_{i+k-1})]_+ ,
$$
using cyclic subscripts. In particular, for $n\ge3$ the $k=2$
term alone lower-bounds the excess.

**Proof.** Conditional on the slope, two length-$h$ intervals whose
start points have forward separation $d$ intersect in measure
$[h-d]_++[h-(1-d)]_+$. This counts intersections by each possible
direction on the unit circle. Summing over labels and unordered
pairs is therefore equivalent to summing over ordered neighbours
at every cyclic rank distance $k=1,\ldots,n-1$, using the forward
gap sum for each direction. Conditional on the slope, the expected
retained count is $n/2$. By Proposition 1 the loss from this count
to occupancy is exactly $m\sum_i[h-g_i]_+$, cancelling the rank-1
contribution. Reflection of the circle permutes the complete sum
for each rank, so it is immaterial whether we use phases or point
positions for the gap ordering. Taking the slope expectation
gives the identity by the pair lemma. ∎

For a cyclic Sidon set of size $b$, averaging over its translates gives
a normalized extraction guarantee of $b\mathbb E[H]/(m\sqrt n)$.
This follows by taking one point from each occupied fibre in the
translate and applying the accepted Freiman argument. We report
$\mathbb E[H]/\sqrt{mn}$ as the proxy for $b\sim\sqrt m$, and
$(p-1)\mathbb E[H]/(m\sqrt n)$ for the available Ruzsa moduli
$m=p(p-1)$. The proxy is at most
$\min(\sqrt{m/n},1/(2\sqrt{m/n}))$ since $H\le m$ and
$\mathbb E[H]\le n/2$. Outside $0.14\le m/n\le2$
this upper bound is below $0.375$.

## Exact triple collision probability

Write $a<b<c$ for an integer triple and
$(p,q)=((b-a)/d,(c-a)/d)$, where $d=\gcd(b-a,c-a)$.
Then $0<p<q$, $\gcd(p,q)=1$ and the adjacent-gap ratio is
$(q-p)/p$. Write $\langle x\rangle$ for the centered representative
of $x\bmod 1$ in $[-1/2,1/2)$.

**Theorem 2.** The probability $P_m(p,q)$ that all three are retained in
one fibre is given exactly by
$$
 P_m(p,q)=m\int_0^1
 \big[h-\operatorname{span}(0,\langle pt\rangle,\langle qt\rangle)\big]_+
 \,dt,
$$
where the span is the maximum minus the minimum. The formula can be
evaluated as a finite rational sum. Take the sorted cuts at $0,1$
and at $t\in[0,1]$ for which $Dt\bmod1$ is in
$\{0,h,1-h,1/2\}$ for some $D\in\{p,q,q-p\}$. On each segment
multiply the segment length by the integrand at its midpoint.

For $q+\min(p,q-p)\le2m$, the answer simplifies to $1/(4mq)$.
For all heights,
$$
 \left|P_m(p,q)-\frac1{8m^2}\right|
 \le \min\left(\frac1{4mq},\frac1{2q^2}\right).
$$
Also $P_1(p,q)=1/8$ for every primitive integer triple.

**Proof.** Conditional on the slope, $v=\{am\theta+\eta\}/m$ is
uniform on $[0,1/m)$, independently of the slope. The normalized
slope is $t=d\theta\bmod1$, uniform on $[0,1)$. A collision requires
the three positions within the retained part of the common fibre to be
$v,v+\langle pt\rangle,v+\langle qt\rangle$ in $[0,h)$.
Indeed, any two normalized positions in one retained fibre differ by
less than $h\le1/2$. Their centered difference is therefore the
actual difference within the fibre. Conversely, when all three
positions belong to $[0,h)$, the floor labels agree modulo $m$.
The set of allowed $v$ is an interval of length
$[h-\operatorname{span}]_+$. This proves the integral. The cuts fix
the centered representative branches, the order of the three
positions, and whether their span is at most $h$. The integrand is
affine in each open segment, so midpoint quadrature is exact.

Suppose $p+q\le2m$. If the integrand is positive, there are integers
$k,l$ with $|pt-k|<h$ and $|qt-l|<h$. Thus
$|qk-pl|<(p+q)h\le1$, giving $qk=pl$. Coprimality forces
$k=pj,l=qj$ for an integer $j$. Conversely, for
$|t-j|<h/q$ the centered residues are $p(t-j)$ and $q(t-j)$,
so the span is $q|t-j|$. There is one such triangle per period,
with area $h^2/q$, giving $m h^2/q=1/(4mq)$.
Reflecting the triple preserves its collision probability because
negating all points has the same effect as negating the uniform
slope modulo 1. Translating the reflected triple to start at 0
only changes the common phase, which is uniform modulo a fibre.
This exchanges $p$ with $q-p$ and gives the stated threshold.

For the first error bound, condition on $y=\langle qt\rangle$.
The conditional distribution of $x=\langle pt\rangle$ is uniform
on a shifted $q$-point grid of the circle, because multiplication by
$p$ permutes residues modulo $q$. For fixed $v\in[0,h)$ and
$y\in[-v,h-v)$, the allowed $x$ lie in the arc $[-v,h-v)$.
The grid's proportion in any half-open arc of length $h$ differs
from $h$ by at most $1/q$, by counting consecutive grid points.
Replacing the grid by an independent continuous uniform $x$ gives
$m h^3=1/(8m^2)$. The error is at most $m h^2/q=1/(4mq)$
after integrating over the allowed $v,y$.

For the second bound, write
$f_y(x)=[h-\operatorname{span}(0,x,y)]_+$ for centered $x,y$.
It vanishes for $|y|\ge h$. For $0\le y<h$, it rises with
slope 1 from $y-h$ to 0, is constant from 0 to $y$, falls with
slope $-1$ from $y$ to $h$, and is zero elsewhere. Negative $y$
reflects this trapezoid. Its derivative jumps have total absolute
size at most 4 on the circle. Join consecutive grid values by straight
lines. The integral of this interpolant is the grid average.
In an interval of length $\Delta=1/q$, a single slope jump $J$ at
distance $u$ from its left endpoint contributes signed integrated
interpolation error $J u(\Delta-u)/2$. This follows by subtracting
the affine part and integrating the interpolating line and the hinge
$J(x-u)_+$. For multiple jumps these errors add. The sum of their
absolute values is at most $4\Delta^2/8=1/(2q^2)$. Integrate over
the $y$-interval of length $2h=1/m$, and multiply by $m$ to
obtain the second bound.

Finally, $m=1$ has a single fibre, so collisions are just simultaneous
retentions. Adding $1/2$ to the phase modulo 1 interchanges retention
and rejection for all three points. It gives equal probabilities for
retaining all three and retaining none. The accepted single and pair
probabilities are $1/2$ and $1/4$, respectively. Inclusion–exclusion
therefore gives $\Pr(\text{none})=1-3/2+3/4-\Pr(\text{all})$,
yielding $1/8$ for each. ∎

**Corollary 3.** An irrational gap ratio gives the independent value
$1/(8m^2)$ in the long-slope average. With the original finite uniform
slope interval and real inputs, the ratio alone can give different
probabilities.

**Proof.** For real gaps $\alpha=b-a>0$ and $\beta=c-a>\alpha$,
take the slope uniform on $[0,T]$ and the same independent phase.
The integral in Theorem 2 is now the time average of the continuous
function $[h-\operatorname{span}(0,x,y)]_+$ on the torus evaluated at
$x=\langle\alpha t\rangle,y=\langle\beta t\rangle$. This function
has value zero at any centered-coordinate seam, so it is continuous
also when $m=1$. If $\beta/\alpha$ is irrational, every nonconstant
Fourier character along the orbit has nonzero frequency
$k\alpha+l\beta$, and its time average tends to zero by integrating
the exponential. Approximating the continuous function uniformly by
trigonometric polynomials gives its torus integral in the limit.
For independent uniform $x,y$, conditioning on $v\in[0,h)$
again gives $m h^3$. To see the finite-interval dependence on scale,
take the triples $(0,\epsilon,\epsilon\sqrt2)$ with
$0<\epsilon\sqrt2<h$. On $[0,1)$ the span is
$\epsilon\sqrt2 t$, so the one-fibre collision probability is
$1/2-m\epsilon\sqrt2/2$, which varies with $\epsilon$ at the same
ratio. ∎

Some exact values from the triple checker are $m P_m$.

| $(p,q)$ | $m=1$ | $m=3$ | $m=5$ | $m=20$ |
|---|---:|---:|---:|---:|
| (1, 2) | 1/8 | 1/8 | 1/8 | 1/8 |
| (1, 3) | 1/8 | 1/12 | 1/12 | 1/12 |
| (2, 5) | 1/8 | 1/20 | 1/20 | 1/20 |
| (3, 7) | 1/8 | 13/336 | 1/28 | 1/28 |
| (9, 17) | 1/8 | 205/4896 | 121/4896 | 1/68 |
| (34, 89) | 1/8 | 27739/665720 | 3329/133144 | 4127/665720 |
| (137, 373) | 1/8 | 502493/12059836 | 301495/12059836 | 150733/24119672 |

**Corollary 4.** Additive energy and the number of 3-term progressions
together do not determine the expected number of occupied fibres.

**Proof.** Take $\{0,1,3\}$ and $\{0,3,7\}$ at $m=3$.
Each triple is Sidon, so each has ordered additive energy 15 and zero
nonconstant 3-term progressions. For three points, inclusion–exclusion
within each fibre gives $\mathbb E H=3/2-3/(4m)+P_m$.
We have $P_3(1,3)=1/36$ by the small-height case.
For $(p,q)=(3,7)$, the possible integers $qk-pl$ on a collision are
$0,\pm1$ because $|qk-pl|<10/6$. The case 0 contributes $1/84$.
For $qk-pl=1$, the unique branch modulo 1 has $(k,l)=(1,2)$.
Here $x=3t-1$ and $y=7t-2$. The inequalities $|x|,|y|,|x-y|<1/6$
intersect in $5/18<t<7/24$. On this interval $x<0$ and $x<y$,
so the span is $1-3t$ up to $2/7$ and $4t-1$ after $2/7$.
This gives a triangle of width $1/72$ and height $1/42$ in the
integrand of Theorem 2. Its contribution is $3/(2\cdot72\cdot42)$.
The branch $qk-pl=-1$ contributes the same amount by $t\mapsto1-t$.
The total is $13/1008$, which differs from $1/36$. ∎

## Numerical protocol

- The two-interval set splits $[0,n-1]$ in half and shifts the upper
  half by $5n$. The rank-two sets enumerate the first $n$ pairs
  $i=x+w y$ with $0\le x<w=\lceil\sqrt n\rceil$ and map
  $i\mapsto x+B y$, using radices $B=2w$ and $B=8n+1$.
  Both radices preserve and reflect all two-sum equalities of the
  real model $x+\sqrt2\,y$, since the $x$-coordinate difference
  of two sums has absolute value less than $B$. The rank-three box
  uses three base-$\lceil n^{1/3}\rceil$ digits with doubled radix.
  Random blocks use width $w$ with starts sampled without replacement
  from 10,000 radix-$2w$ blocks.
- The two random subsets are sampled without replacement from
  $[0,2n-1]$ and $[0,n^2-1]$ with one fixed realization each
  per size. The squares use $i^2$ for $0\le i<n$.
  The Sidon set is $2p i+(i^2\bmod p)$ for $0\le i<n$ and the
  first prime $p\ge n$. In a sum equality the low parts differ by
  less than $2p$, so the index sums and low-part sums agree.
  Reduction modulo $p$ then gives equal index sums and equal sums of
  squares, hence equal products as $p$ is odd. The index pairs are
  roots of the same monic quadratic over the prime field and agree
  as unordered pairs in $[0,n-1]$.
- The energy count is ordered. If $r(d)$ counts ordered differences
  equal to $d$, then $E(A)=\sum_d r(d)^2=n^2+2\sum_{d>0}r(d)^2$
  by rearranging $a+b=c+d$ as $a-c=d-b$.
  The code counts each nonconstant 3-AP once in increasing order,
  by testing $2b-a\in A$ for every $a<b$. The interval and Sidon
  counts are checked against their closed forms.
- We sample 65,536 slopes to choose a modulus and use a fresh batch
  of 65,536 to estimate the selected score and occupancy at $m=3n/4$.
  The same slope draws across moduli in the selection batch reduce
  noise in their comparison. The scan uses the listed ratios rounded
  to integer moduli, plus every Ruzsa modulus in the range and $3n/4$.
  “Best” refers to the selected grid point. Close grid points often
  give nearly equal results. Table errors are one validation standard
  error over slopes for the fixed set, so they exclude variation
  between random realizations of a family.
- Sampling uses the uniform 56-bit slope grid. Integer arithmetic
  calculates every residue modulo $2^{56}$ before converting the
  gaps to float64. A continuous uniform slope can be coupled to its
  rounded-down grid point within $2^{-56}$. In the circular union
  from Proposition 1, translating one interval by $s$ changes its
  measure in symmetric difference by at most $2|s|$. Thus the
  score changes by at most
  $2\sqrt{m/n}\sum_{a\in A}|a-\min A|\,2^{-56}$.
  The default families have diameter below $8\cdot10^7$, making
  this bound below $10^{-5}$ for all tested parameters.
- The CSV records the occupancy estimates and their standard errors at
  every modulus, the exact pair baseline evaluated numerically, the
  Poisson reference, the energy, the progression count, and the selected
  moduli. The correlations use $(\mathbb E H-\text{pair baseline})/n$
  at $m=3n/4$, against $E(A)/n^3$ and the 3-AP count divided by $n^2$.
  Each row correlates ten fixed sets at that size and is descriptive.

Reproduce offline from this directory with Python 3 and NumPy
(the run used NumPy 1.26.4).

    python3 triples.py
    python3 occupancy.py > occupancy.csv
    python3 summarize.py occupancy.csv

The triple checker compares the rational sum against a separate
rational integration of the circular-gap occupancy, using the
three-point inclusion–exclusion identity. It also checks reflection,
the small-height formula and both error bounds on primitive triples
with $q\le16$ at six moduli.

## Results

At $n=3072$ and $m=2304$, the pair bound gives 1024.17 occupied
fibres and the Poisson model gives 1121.09. The Sidon and sparse
random sets are closest to the pair bound at each of the three
sizes, and are also close to Poisson. At the largest size they
produce about 97 extra fibres above the pair bound, or about $0.032n$.
The interval produces about 203 extra fibres, or $0.066n$.

The weakest tested normalized proxy gains are around $0.4513$,
at $m/n$ near 0.40. This agrees with the Poisson optimum, about
$0.4513$. To obtain that optimum, write $y=n/(2m)$, so the Poisson
proxy is $(1-e^{-y})/\sqrt{2y}$. Its derivative has the sign of
$1+2y-e^y$, which has one positive zero by strict concavity and its
positive derivative at 0. The interval's proxy is around $0.494$
at $m/n$ near 0.46. At $n=3072$ the smallest selected finite Ruzsa
score is $0.44453$, for the Sidon example at $p=37$.

The excess over the pair bound moves with both energy and 3-AP
counts in this sample. The two rank-two encodings have identical
energy and 3-AP counts. At $n=3072$, their occupancy estimates
differ by about 17 fibres at $m/n=0.75$. Corollary 4 proves that
these two statistics cannot recover the exact occupancy, even
on Sidon sets. A bound in terms of those statistics would still
be possible. For a structure/randomness proof, the remaining gap
is a uniform excess estimate or a quantitative argument covering
the sets with small excess. The measured coefficients apply to
the tested inputs.

| N | Family | Best grid c | Proxy ± SE | Ruzsa p | Ruzsa score ± SE | Occupied at c=0.75 ± SE | Pair | Poisson |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 128 | dense_random | 0.438 | 0.46794 ± 0.00034 | 7 | 0.42600 ± 0.00029 | 48.91 ± 0.04 | 42.83 | 46.71 |
| 128 | interval | 0.461 | 0.49356 ± 0.00058 | 7 | 0.44062 ± 0.00046 | 51.03 ± 0.06 | 42.83 | 46.71 |
| 128 | random_blocks | 0.398 | 0.45345 ± 0.00023 | 7 | 0.41598 ± 0.00021 | 47.00 ± 0.02 | 42.83 | 46.71 |
| 128 | rank2_gap | 0.438 | 0.46718 ± 0.00044 | 7 | 0.42345 ± 0.00038 | 48.94 ± 0.04 | 42.83 | 46.71 |
| 128 | rank2_wide | 0.438 | 0.46110 ± 0.00046 | 7 | 0.41863 ± 0.00039 | 48.08 ± 0.05 | 42.83 | 46.71 |
| 128 | rank3_gap | 0.422 | 0.45749 ± 0.00035 | 7 | 0.41748 ± 0.00031 | 47.79 ± 0.04 | 42.83 | 46.71 |
| 128 | sidon | 0.398 | 0.45205 ± 0.00006 | 7 | 0.41551 ± 0.00005 | 46.78 ± 0.01 | 42.83 | 46.71 |
| 128 | sparse_random | 0.398 | 0.45244 ± 0.00007 | 7 | 0.41587 ± 0.00007 | 46.82 ± 0.01 | 42.83 | 46.71 |
| 128 | squares | 0.398 | 0.45339 ± 0.00016 | 7 | 0.41607 ± 0.00014 | 47.05 ± 0.02 | 42.83 | 46.71 |
| 128 | two_intervals | 0.422 | 0.46741 ± 0.00048 | 7 | 0.42417 ± 0.00041 | 48.59 ± 0.05 | 42.83 | 46.71 |
| 768 | dense_random | 0.440 | 0.46758 ± 0.00034 | 19 | 0.45507 ± 0.00034 | 293.51 ± 0.23 | 256.17 | 280.27 |
| 768 | interval | 0.460 | 0.49299 ± 0.00058 | 19 | 0.47982 ± 0.00056 | 305.59 ± 0.33 | 256.17 | 280.27 |
| 768 | random_blocks | 0.400 | 0.45222 ± 0.00014 | 19 | 0.43926 ± 0.00014 | 281.06 ± 0.08 | 256.17 | 280.27 |
| 768 | rank2_gap | 0.445 | 0.46690 ± 0.00044 | 19 | 0.45445 ± 0.00043 | 293.66 ± 0.26 | 256.17 | 280.27 |
| 768 | rank2_wide | 0.440 | 0.46089 ± 0.00046 | 19 | 0.44856 ± 0.00045 | 288.59 ± 0.27 | 256.17 | 280.27 |
| 768 | rank3_gap | 0.440 | 0.45559 ± 0.00036 | 19 | 0.44338 ± 0.00035 | 286.00 ± 0.21 | 256.17 | 280.27 |
| 768 | sidon | 0.400 | 0.45132 ± 0.00003 | 19 | 0.43825 ± 0.00002 | 280.31 ± 0.01 | 256.17 | 280.27 |
| 768 | sparse_random | 0.400 | 0.45151 ± 0.00003 | 19 | 0.43844 ± 0.00003 | 280.40 ± 0.02 | 256.17 | 280.27 |
| 768 | squares | 0.400 | 0.45186 ± 0.00010 | 19 | 0.43893 ± 0.00010 | 281.00 ± 0.06 | 256.17 | 280.27 |
| 768 | two_intervals | 0.421 | 0.46753 ± 0.00048 | 19 | 0.45495 ± 0.00047 | 291.59 ± 0.28 | 256.17 | 280.27 |
| 3072 | dense_random | 0.434 | 0.46775 ± 0.00034 | 37 | 0.46139 ± 0.00034 | 1174.77 ± 0.90 | 1024.17 | 1121.09 |
| 3072 | interval | 0.460 | 0.49448 ± 0.00058 | 37 | 0.48734 ± 0.00056 | 1227.20 ± 1.33 | 1024.17 | 1121.09 |
| 3072 | random_blocks | 0.400 | 0.45169 ± 0.00011 | 37 | 0.44499 ± 0.00010 | 1122.65 ± 0.24 | 1024.17 | 1121.09 |
| 3072 | rank2_gap | 0.440 | 0.46598 ± 0.00044 | 37 | 0.45959 ± 0.00044 | 1172.36 ± 1.05 | 1024.17 | 1121.09 |
| 3072 | rank2_wide | 0.434 | 0.46152 ± 0.00045 | 37 | 0.45524 ± 0.00045 | 1155.10 ± 1.08 | 1024.17 | 1121.09 |
| 3072 | rank3_gap | 0.434 | 0.45578 ± 0.00035 | 37 | 0.44958 ± 0.00035 | 1145.13 ± 0.85 | 1024.17 | 1121.09 |
| 3072 | sidon | 0.400 | 0.45128 ± 0.00001 | 37 | 0.44453 ± 0.00001 | 1121.15 ± 0.03 | 1024.17 | 1121.09 |
| 3072 | sparse_random | 0.400 | 0.45131 ± 0.00002 | 37 | 0.44456 ± 0.00001 | 1121.19 ± 0.04 | 1024.17 | 1121.09 |
| 3072 | squares | 0.400 | 0.45135 ± 0.00007 | 37 | 0.44465 ± 0.00007 | 1122.00 ± 0.17 | 1024.17 | 1121.09 |
| 3072 | two_intervals | 0.434 | 0.46677 ± 0.00048 | 37 | 0.46042 ± 0.00047 | 1163.88 ± 1.12 | 1024.17 | 1121.09 |

| N | Pearson energy | Spearman energy | Pearson 3-AP | Spearman 3-AP |
|---:|---:|---:|---:|---:|
| 128 | 0.912 | 0.912 | 0.979 | 0.924 |
| 768 | 0.925 | 0.924 | 0.984 | 0.960 |
| 3072 | 0.917 | 0.906 | 0.983 | 0.979 |
