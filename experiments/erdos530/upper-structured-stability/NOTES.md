# Counterexamples to the eight-block stability hypothesis

At both proposed coefficients, \(89/100\) and \(3/4\), the deterministic
hypothesis of Theorem 3 in *Cyclic Sidon containers for the eight-block
host* is false. For every sufficiently large even \(M\), there are more
than \(\exp(\sqrt M/5)\) seeds of the required size that fail both of
its alternatives. Each seed admits many independent choices between
two lifts of a residue. Its residues are concentrated in half of its
natural period. The choices obstruct approximation at other periods.
Two explicit finite witnesses, at \(M=3272\) and \(M=15960\), also
admit direct checks over every permitted period.

For each sufficiently large \(M\) in the construction, the probability
that its eight-block host contains even one of the paired-lift seeds
is exponentially small in \(\sqrt M\). Theorem B proves this for a
larger class in which the template, its period and its containing
progression can all be selected after thinning. Whether the eight-block
host achieves either unrestricted coefficient remains open.

## The statement being tested

Write \(I_M=\{0,\ldots,M-1\}\), \(m=\sqrt M\), \(h=\sqrt{M/2}\),
and let \(\ell(n)\) be the minimum over \(n\)-point real sets of the
largest cardinality of a Sidon subset. Sidon means uniqueness of
unordered pair sums, including doubles. For reduction \(\pi_v\) modulo
the positive integer \(v\), set
\[
 d_v(S,T)=|S|-|\pi_v(S)\cap T|,\qquad
 R_S(x)=|\{(s,u,z)\in S^3:s+u-z=x\}|.
\]
The random host \(A_M\) deletes sites independently with probabilities
\((55,62,30,53,62,64,28,46)/100\) in blocks indexed by
\(\lfloor 8x/M\rfloor\).

**Theorem 3 of the source (conditional).** Choose either row.

| Target \(c\) | Template density \(a\) | Edits \(\rho\), in units of \(m\) |
|---:|---:|---:|
| \(89/100\) | \(19/20\) | \(1/100\) |
| \(3/4\) | \(499/500\) | \(1/300\) |

Suppose that for every sufficiently large even \(M\), each integer
Sidon \(S\subseteq I_M\) of exactly \(k=\lceil ch\rceil\) sites
satisfies at least one of the following conditions.

1. There are \(1\le v\le2M\) and a cyclic Sidon set
   \(T\subseteq\mathbb Z/v\) with \(|T|\ge a\sqrt v\) and
   \(d_v(S,T)\le\rho m\).
2. An integer arithmetic progression \(P\subseteq I_M\) containing \(S\)
   has at most \(m/5\) points \(x\in P\setminus S\) with
   \(R_S(x)<M^{1/4}\). The full interval is allowed.

Then for every sufficiently large \(n\) there is an \(n\)-point integer
set in \(I_{2n}\) whose largest Sidon subset has size strictly less
than \(c\sqrt n\). In particular \(\ell(n)<c\sqrt n\). Condition 1
alone also suffices if it holds for every seed. The conditions concern
sets before thinning. This is Theorem 3 as submitted in task t-fd787424a0
at commit 800ed59. Its review at swarm entry 9262 gives a separate
two-interval counterexample for the \(3/4\) row.
[Source, §§2–3](../upper-structured-host/NOTES.md)

## Theorem A. Both alternatives fail

For each of the two \(c\)'s and every sufficiently large even \(M\),
more than \(\exp(m/5)\) distinct \(k\)-point integer Sidon sets
\(S\subseteq I_M\) satisfy both assertions below.

* For **every** \(1\le v\le2M\) and cyclic Sidon \(T\subseteq\mathbb Z/v\)
  of size at least \((19/20)\sqrt v\), one has \(d_v(S,T)>m/20\).
* **Every** integer progression \(P\subseteq I_M\) containing \(S\) has
  more than \(33m/100\) points \(x\in P\setminus S\) with \(R_S(x)\le4\).

These inequalities contradict each row's universal hypothesis, since
\(4<M^{1/4}\) eventually.

### Constructing the seeds

Put \(\beta=c/\sqrt2\), so \(k=\lceil\beta m\rceil\). Take the smallest
prime \(p\ge k+1\). The prime number theorem gives \(p/k\to1\), since
for every fixed \(\epsilon>0\) there is eventually a prime between
\(k+1\) and \((1+\epsilon)(k+1)\). Put \(L=p(p-1)\). The Ruzsa set
in \(\mathbb Z/L\) has \(p-1\) elements. Indeed under the Chinese
remainder identification with \(\mathbb Z/(p-1)\times\mathbb F_p\)
it is \(\{(i,g^i)\}\) for a primitive root \(g\). A pair sum gives both
the sum and product of the two powers of \(g\), hence their unordered
pair as the roots of a monic quadratic. Keep any \(k\) elements.
[Park, cyclic construction](https://doi.org/10.5281/zenodo.24528338)
· [Bailleul and Riblet, §2 and the prime-scale argument](https://arxiv.org/abs/2605.03181)

Set \(w=2L-1\) and \(H=\min(L,\max(0,M-w))\). Some translate of the
chosen set modulo \(L\), written \(B\subset I_L\), has
\(s=|B\cap I_H|\ge kH/L\), by averaging over translates. Its integer
pair sums are distinct and belong to \([0,2L-2]\). Thus \(B\) is also
cyclic Sidon modulo \(w\). For \(r\in B\cap I_H\) either \(r\) or
\(r+w\) may be used. Use \(r\) for the other labels. Every resulting
set lies in \(I_M\) and is Sidon, since reducing a sum equality modulo
\(w\) identifies the pair of labels and each label has one chosen lift.

As \(M\to\infty\), \(L/M\to\beta^2\), \(w/M\to c^2\), and
\[
 s/m\ \ge\ \sigma(c)-o(1),\qquad
 \sigma(c)=\beta\min\{1,\beta^{-2}-2\}>33/100.
 \tag{1}
\]
Fix the *least* of the \(s\) labels with a choice at its lower lift
and the *greatest* at its upper lift. Choose the other \(s-2\) lifts
by independent fair coins. These \(2^{s-2}\) outcomes are distinct.
The randomness in this proof is only in the choice of \(S\).

### Every progression contains many unused lifts

If a progression has step \(d\nmid w\), it contains at most one option
for each of the \(s-2\) fair choices. Its probability of containing
\(S\) is at most \(2^{-(s-2)}\). There are \(O(M^3)\) progressions
of at least two points, by counting start, positive step and length.
With probability \(1-\exp(-\Omega(m))\), every containing progression
has step dividing \(w\).

In such a progression the unused lift of each of the \(s\) labels is
congruent to its chosen lift modulo \(d\). Both options lie between
the two fixed sites, hence the unused lift belongs to \(P\setminus S\).
Write \(x\) for this lift and \(y\) for its partner in \(S\).
Replacing \(y\) by \(x\) gives another Sidon section. Thus every
representation \(x=s_1+s_2-z\) from \(S\) uses \(y\), since otherwise
\(s_1+s_2=x+z\) would violate Sidon in the new section. There are at
most two ordered representations with \(z=y\) by sum uniqueness, and
at most one in each of the roles \(s_1=y\), \(s_2=y\) by uniqueness of
the nonzero ordered difference \(x-y\). This gives \(s\) distinct
points with \(R_S(x)\le4\).

### Small periods and the period \(w\)

A cyclic Sidon set satisfies \(|T|(|T|-1)\le v-1\), by uniqueness
of nonzero ordered differences. For \(v\le w/3\) it follows that
\[
 d_v(S,T)/m\ \ge\ \beta-c/\sqrt3-o(1)>1/20 .
 \tag{2}
\]
Since \(w\) is odd, its only divisor greater than \(w/3\) is \(w\).
At \(v=w\) every choice projects to \(B\subset I_L\). We bound the
number of marks that any dense cyclic template can put in this half.

Write \(a_0=19/20\). For \(|T|\ge a_0\sqrt w\), let \(n_1,n_2\) count
its standard representatives in the two intervals of lengths
\(\ell_1=L,\ \ell_2=L-1\). The window inequality gives
\[
 \sum_{i=1}^2\frac{n_i^2}{\ell_i+u}\le1+\frac{|T|-1}{u}
 \qquad (u=\lceil w^{3/4}\rceil).
\]
Indeed, place a window of \(u\) consecutive sites at each mark,
using separate extended intervals for the two cells. Each positive
difference \(j<u\) contributes at most \(2(u-j)\) off-diagonal
overlaps in total. The diagonal contributes \(u|T|\). Apply
Cauchy–Schwarz in each cell and divide by \(u^2\).
[Weighted window inequality, Lemma 6](../upper-hosts/NOTES.md)

Every subsequential limit \((x,y)\) of \((n_1,n_2)/\sqrt w\) satisfies
\(2(x^2+y^2)\le1,\ x+y\ge a_0\). Thus \(x\le1/\sqrt2<a_0\) and
\(2(x^2+(a_0-x)^2)\le1\). This yields the uniform bound
\[
 n_1/\sqrt w\le \eta+o(1),\qquad
 \eta=\frac{a_0+\sqrt{1-a_0^2}}2.
\]
Consequently \(d_w(S,T)/m\ge\beta-c\eta-o(1)>1/20\) in both rows.

### All other periods, including templates selected after the lifts

Use the cyclic covering theorem at \(a_0\). For each \(v\) there are
\(\exp(O(v^{7/16}\log v))\) predetermined containers that cover every
cyclic Sidon \(T\) of size at least \(a_0\sqrt v\). Each container
\(C\) contains a cyclic Sidon set \(D\) with
\[
 |C\setminus D|\le(b+o(1))\sqrt v,\qquad
 b=\frac{a_0(1-a_0^2)}{2a_0^2-1}=\frac{741}{6440}.
\]
In the range \(w/3<v\le2M\) the error is uniform and
\(|C\setminus D|<m/6\) eventually, since \(b\sqrt2<1/6\).
[Cyclic covering theorem, Theorem 1](../upper-structured-host/NOTES.md)

To obtain the cover, choose inside a target a seed \(D\) of size
\(n=\lceil a_0\sqrt v\rceil\). It misses
\(e=v-1-n(n-1)\) nonzero directed differences. Let \(X\) consist of
the sites outside \(D\) with fewer than \(r=\lceil v^{1/4}\rceil\)
ordered representations \(d_1+d_2-d_3=x\) from \(D\), and put
\(b_X=|X|\). Count \(F\) pairs \((d,x)\in D\times X\) for which \(d-x\)
is a missing difference. A present difference determines the other
two entries of an ordered representation. Thus \(F\ge(n-r)b_X\).
Two distinct \(x,x'\) share at most one such label \(d-x=d'-x'\), since
\(d-d'=x-x'\). Cauchy–Schwarz on the \(e\) labels gives
\(F^2\le e(F+b_X^2)\). Monotonicity of \(F^2/(F+b_X^2)\) for \(F>0\)
gives \(b_X\le e(n-r)/((n-r)^2-e)=(b+o(1))\sqrt v\) whenever
\(b_X>0\) and \(v\) is large. The denominator divided by \(v\) tends
to \(2a_0^2-1>0\).

At each remaining site outside \(D\), the \(r\) or more representations
give at least \(r/162\) pairwise disjoint witnesses of at most three
seed marks. Each support has at most 27 orderings with repetitions,
and each seed mark belongs to at most two supports, by fixing its
negative role (one unordered sum) or its positive role (one nonzero
ordered difference). A greedy choice removes at most six supports
at a time. Sample seed marks with probability \(p_0=v^{-1/16}\).
The probability that some such site lacks a fully sampled witness is
at most \(v\exp(-p_0^3r/162)=o(1)\). Markov's inequality gives a
sample of at most \(2p_0 n\) marks that detects every such site.
The one-step container of that sample consists of all residues that
can be added to it while preserving Sidon. It contains the original
target and is contained in \(D\cup X\). Enumerating these small
samples and fixing one certifying seed per retained container gives
the quoted family before the lifts are chosen.

Fix \(v\) in this range with \(v\nmid w\). The two options in each
pair \((r,r+w)\) have different residues. Across different labels,
a repeated option residue requires \(r-r'=jv+ew\) with
\(e\in\{-1,0,1\}\) and \(|j|\le4\), since
\(|r-r'|\le(w-1)/2\) and \(v>w/3\). Each of these at most 27 values,
if nonzero, determines at most one ordered pair of labels by the
integer Sidon property of \(B\). Removing at most 54 labels therefore
makes the remaining option pairs disjoint modulo \(v\).

At most one remaining pair lies entirely in \(D\), as every pair has
the same nonzero ordered difference \(w\bmod v\). Every further pair
lying entirely in \(C\) uses a distinct residue of \(C\setminus D\).
After also setting aside the two fixed choices, at least
\(s-57-|C\setminus D|\) independent fair choices have at most one
option in \(C\). Their expected number of sites outside \(C\), after
projection, exceeds \(3m/40\) for large \(M\), since
\((33/100-1/6)/2>3/40\). Hoeffding's inequality for at most \(k=O(m)\)
independent indicators bounds the probability of at most \(m/20\)
such sites by \(\exp(-\Omega(m))\), uniformly in \(v,C\).
There are \(O(M)\) periods and \(\exp(o(m))\) containers in total.
Outside an event of exponentially small probability, every such
container misses more than \(m/20\) chosen sites. For every
\(T\subseteq C\) this is a lower bound on \(d_v(S,T)\), which also
counts any repeated lifts over \(T\).

Combining the two probability bounds leaves a fraction
\(1-\exp(-\Omega(m))\) of the \(2^{s-2}\) choices. By (1) and
\(\log 2>2/3\), their number exceeds \(\exp(m/5)\). This proves
Theorem A. The following strict lower bounds are rounded down to
thousandths. The checker encloses the square roots by rationals.

| \(c\) | \(\sigma(c)\) | Small periods \(\beta-c/\sqrt3\) | At \(w\), \(\beta-c\eta\) | Other periods, limiting lower bound on expected misses divided by \(m\) |
|---:|---:|---:|---:|---:|
| \(89/100\) | 0.330 | 0.115 | 0.067 | 0.083 |
| \(3/4\) | 0.530 | 0.097 | 0.056 | 0.183 |

The last column uses \((\sigma(c)-b\sqrt2)/2\). The expectation is
for each fixed container before the union bound.

## Two explicit finite counterexamples

**Proposition (computed exactly).** The coordinates in the accompanying
checker give witnesses for the two original rows. The table reports
computations with integers.
The infinite family in Theorem A follows from the paper proof.

| \(c\) | \(M\) | \(k\) | Poorly represented sites in the span | Injective Sidon projections | Least shortfall in template size | Periods admitting a qualifying template |
|---:|---:|---:|---:|---:|---:|---:|
| \(89/100\) | 3272 | 36 | 1253 | 504 | 3 | 0 of 6544 |
| \(3/4\) | 15960 | 67 | 7821 | 2230 | 19 | 0 of 31920 |

**Certificate.** Each ruler has distinct integer pair sums and the gcd
of its differences is one. Any containing progression therefore
contains its whole span. The checker enumerates ordered triples and
counts \(x\) outside the seed in that span with \(R_S(x)^4<M\).
Both counts exceed \(m/5\).

In both rows \(\rho^2M<1\), so the first alternative requires
\(d_v(S,T)=0\). A \(k\)-site section requires \(v\ge k(k-1)+1\).
For every remaining \(v\le2M\), reduce the integer pair sums modulo
\(v\). Fewer than \(\binom{k+1}{2}\) residues preclude an injective
Sidon projection. For a projection that passes this test write \(S_v\)
for its marks, \(P=S_v+S_v\) and \(D=(S_v-S_v)\setminus\{0\}\).
Any extra residue \(x\) of a Sidon extension is outside \(P-S_v\)
and satisfies \(2x\notin P\). Partition these possible extras into
groups as follows. Start with the least unassigned residue, then
repeatedly take the least unassigned residue that conflicts with
every member of the current group. A conflict between \(x,y\) means
\(x+y\in P\) or \(y-x\in D\). Either equality forbids a Sidon
extension from using both. Start the next group when no residue can
be added. The shortfall is \(\lceil a\sqrt v\rceil-k\) minus the
number of groups. Its minimum across the injective Sidon projections
is positive in both rows. Thus even a template chosen separately at
each modulus cannot contain the seed.
The first witness was obtained with two lifts of a Ruzsa set as above.
For the second, use marks \(3r+\epsilon_r\) with \(\epsilon_r\in\{0,1\}\)
from part of a Ruzsa set. The two rows are verified from the given
coordinates alone. [Exact checker and coordinates](check.py)

## Corollary. The modular collisions also occur in these seeds

Every seed counted in Theorem A has more than \(m/300\) vertex-disjoint
modular collisions for each \(2M/5\le v\le21M/50\) in the \(89/100\)
row, and more than \(m/440\) for each \(9M/32\le v\le3M/10\) in the
\(3/4\) row. Both exceed the matching sizes required of a surviving
seed by Corollary 4 of the source. [Source, Corollary 4](../upper-structured-host/NOTES.md)

**Proof.** Make an edge on the support of every two distinct unordered
integer pairs with equal sum modulo \(v\). Removing a vertex cover
makes all pair sums distinct modulo \(v\) and the surviving labels
injective, since \(x\equiv y\), \(x\ne y\), would give \(2x\equiv x+y\).
Write \((t_*,\lambda)=(21/50,1/75)\) or \((3/10,1/110)\) in row order.
If at most \(\lambda m\) vertices sufficed, the remaining sites would
give a cyclic Sidon template of size at least
\((\beta-\lambda)m>a_0\sqrt{t_*M}\ge a_0\sqrt v\), with
\(d_v(S,T)\le\lambda m<m/20\). Theorem A excludes this. The union of
a maximal family of disjoint edges is a cover, and each edge has at
most four vertices. Thus the family has more than \(\lambda m/4\) edges.

## Theorem B. A replacement condition on the projected seed

In either row the eight-block host has the following property with
probability \(1-\exp(-\Omega(m))\). No \(k\)-site set \(S\subseteq A_M\)
has the following description.

* There are \(M/2\le v\le2M\), an injective progression
  \(\phi(j)=u+dj\bmod v\) on \(I_L\), and an integer Sidon set
  \(B_0\subset I_L\) with \(|B_0|\ge(1-\tau)\sqrt L\) and
  \(\sqrt L\le H_0 k\), for either parameter choice below.
* The distance satisfies \(d_v(S,\phi(B_0))\le m/100\), using the
  same cardinality formula for any set of residues.

| Local deficit \(\tau\) | Width factor \(H_0\) | Interval cover used | Upper bound on mean hits divided by \(k\) |
|---:|---:|---:|---:|
| \(1/2000\) | \(101/100\) | \(K=96\) | \(0.975495168\) |
| \(1/135\) | \(201/200\) | \(K=35/4\) | \(352889/360000\) |

Thus local density on a progression of residues gives a third
alternative that can be adjoined to Theorem 3. It includes the entire
construction in Theorem A. Indeed take \(v=w\), the image \(I_L\),
and \(B_0=B\). Then \(w/M\to c^2>1/2\), \(k/\sqrt L\to1\), and
\(d_w(S,B)=0\) for every lift assignment. For a single prescribed
\(B\) the source's allowance for prescribed sparse templates already
applies. Theorem B allows every eligible local template simultaneously
at a fixed positive deficit. It also covers the two-interval family
in review entry 9262. There a portion of an integer ruler in \(I_W\),
with \(W\sim k^2\sim 9M/32\), is translated by \(M-W\). Reducing
modulo \(M-W\sim23M/32\) recovers the original integer labels.

**Proof.** If the description is possible,
\(|B_0|\ge k-m/100=\Omega(m)\). Its distinct positive differences give
\(\binom{|B_0|}{2}\le L-1\), so \(L=\Omega(M)\).
For the first parameter choice apply the interval cover with
\(K=96\) at deficit \(1/2000\).
It contains all eligible index sets in \(\exp(o(m))\) containers
of size at most \((1+96/2000)\sqrt L\), uniformly over these lengths.
Map each container into the residue progression. There are only
\(O(M^4)\) choices of \(v,L,u,d\), taking \(u,d\) modulo \(v\).
[Interval cover and its uniform size bound](../upper-large-deficit/NOTES.md)
· [Independent verification](../upper-large-deficit/VERIFY.md)

Each residue has at most two sites in \(I_M\), and each site has
deletion probability at least \(7/25\). Thus its probability of a hit
is at most \(1-(7/25)^2=576/625\), with independence across residue
fibers. The expected number of hits in a mapped container is at most
\[
 U k,\qquad
 U=\frac{576}{625}\left(1+\frac{96}{2000}\right)\frac{101}{100}
   =0.975495168.
\]
For the second parameter choice, the unsigned-distance cover gives
at most \((1+35/(4\cdot135))\sqrt L=(115/108)\sqrt L\) sites per
container, with the same subexponential count. Two sites in a residue
fiber are at least \(M/2\) apart, so their block indices differ by
at least four. The least possible product of their deletion
probabilities is \((28/100)(30/100)=21/250\), attained by blocks
2 and 6 in zero-based order. A singleton has an even larger miss
probability. Thus the hit probability is at most \(229/250\) and
\[
 U=\frac{229}{250}\frac{115}{108}\frac{201}{200}
   =\frac{352889}{360000}.
\]
This parameter choice uses Theorem 1 of the \(35/4\) paper.
[Unsigned-distance cover, Theorem 1](../upper-new-cover/NOTES.md)

For both targets \(c\) and both caps \(U\), \((1-U)\beta>1/100\).
A set in the description would
require at least \(k-m/100\) distinct hits. The excess above the mean
is \(\Omega(m)\). Hoeffding on \(O(m)\) indicators and the union bound
over the predetermined containers prove the claim.

More precisely, let \(\mathcal E_M\) be the \(k\)-site integer Sidon
seeds in \(I_M\) that fail all three conditions. The original
conclusion \(\ell(n)<c\sqrt n\), with a host
in \(I_{2n}\), follows if \(|\mathcal E_M|\le\exp(r_c m)\) for all
sufficiently large even \(M\), with \(r_{89/100}=1/5\) and
\(r_{3/4}=1/6\). The two source exclusions and Theorem B each have
exponentially small failure probability. A fixed residual seed
survives with probability at most \((18/25)^k\). The residual union
has exponentially small probability since
\(\beta\log(25/18)>\beta(14/43)>r_c\). The first inequality follows
from the positive odd-power series for
\(\log((1+z)/(1-z))\) at \(z=7/43\). For \(M=2n\), requiring exactly \(n\)
retained sites costs only a polynomial factor. Round the eight
binomial means to counts of total \(n\) within \(O(1)\) of each mean.
Their sum of means is \(n+O(1)\). Each chosen count is within \(O(1)\)
of a mode of probability at least \(1/(M+1)\), and successive
probability ratios there tend to one. Independence gives the required
polynomial lower bound. A larger surviving Sidon set would contain
a \(k\)-point seed.

The size of \(\mathcal E_M\) is the unresolved step. Theorem A shows
why the original two alternatives and their count allowance alone
cannot prove the desired bound. At ambient scale the deficits
\(1-c/\sqrt2\) exceed \(2/25\). The initial stability theorem,
the smaller-\(K\) estimates, and the \(35/4\) refinement all apply at
smaller deficits. The canonical graph refinement starts from a coarse
cover. Projection in Theorem B supplies such a cover on the shorter
interval for this family. [Initial stability](../upper-stability/NOTES.md)
· [Larger deficits, §6](../upper-large-deficit/NOTES.md)
· [Smaller containers](../upper-smaller-k/NOTES.md)
· [Unsigned-distance cover](../upper-new-cover/NOTES.md)
· [Canonical graph refinement, §1](../upper-canonical-deletion/NOTES.md)

## Checks and sources

Theorems A and B and the collision corollary are paper proofs. Run
the following commands at the repository root.

    python3 -B experiments/erdos530/upper-structured-stability/check.py
    scripts/check.sh

The Python checker uses the standard library. It verifies the constant
comparisons by rational arithmetic and certifies the two finite
counterexamples from their coordinates. The repository script audits
the existing Lean development.
The offline literature comparison used Phal and Gemini for the
one-step representation counts and fingerprints, Park for the Ruzsa
construction and occupied residues, and Bailleul and Riblet for
cyclic sections and prime-scale selection. A wider literature and
priority check was unavailable offline.
[Phal and Gemini, §§3–4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
· [Park](https://doi.org/10.5281/zenodo.24528338)
· [Bailleul and Riblet](https://arxiv.org/abs/2605.03181)
