# A constant gap for weak Sidon sets

A set is weak Sidon if the sums of its unordered pairs of distinct elements
are all different. This is the convention in
[Alon and Erdős (1985)](https://www.renyi.hu/~p_erdos/1985-07.pdf).
The argument below follows the architecture attributed in the task to
[Phal and Gemini](https://github.com/shubhamphal/erdos-530): a sparse
fingerprint gives a container for each near-maximal set, then independent
deletion rules out all those containers. The cited preprint and
[Lean PR](https://github.com/google-deepmind/formal-conjectures/pull/8984)
were unavailable when preparing this note. The proof gives its own window
estimates, fingerprint and deletion bounds, with no dependency on that
preprint. Its constants are chosen for simplicity.

The differences from the strong-Sidon argument described in the task
are the extra window-count contribution from repeated differences and
the exclusion of overlapping pairs that give only a three-term
progression. The fingerprint uses triples of seed elements at a fixed
outside point, and the deletion step uses four-element conflict edges
in a container. This version gives a smaller numerical gap than the
one stated for the strong-Sidon result.

**Theorem.** There is an absolute constant ε > 0 such that, for every
sufficiently large integer N, some N-element set of positive integers has
no weak Sidon subset of size at least (1 − ε)√N. Every cover of that set by
weak Sidon sets has more than √N/(1 − ε) members.

This refutes both the asymptotic largest-subset assertion on page 201
and the covering assertion on page 203 of Alon and Erdős under their
distinct-summand convention.

This is a paper proof. Throughout, [M] means {1,…,M}. All constants used
below are fixed as M tends to infinity.

## Differences and window counts

For weak Sidon S ⊆ [M], write k = |S| and let r(d) be the number of
ordered pairs (u,v) in S² with u − v = d. For d > 0 the pairs must be
pairwise intersecting as unordered pairs. Indeed, disjoint pairs of
difference d would give equal sums of distinct pairs. The graph of all
integer pairs at distance d is a union of paths, so at most two such
edges can be pairwise intersecting. A repeated positive difference
therefore gives a three-term arithmetic progression. Two distinct
progressions with the same midpoint would give two distinct pairs with
the same sum. There are thus at most k repeated positive differences,
and r(d) ≤ 2 whenever d ≠ 0.

For a positive integer h, put a_h(d) = max(h − |d|,0) and
F_h(t) = |S ∩ [t,t+h−1]| for 2−h ≤ t ≤ M. There are L_h = M+h−1
windows. Each element belongs to h windows and a pair at signed
difference d belongs to a_h(d) windows. Consequently

    Σ_t F_h(t) = hk,
    Σ_t F_h(t)^2 = hk + Σ_{d≠0} a_h(d) r(d) ≤ h² + 3hk.

Here the total weight over signed differences is h², and at most 2k
nonzero differences contribute a second copy of weight at most h.
Cauchy–Schwarz gives h²k²/L_h ≤ h²+3hk. Since
binom(k,2) ≤ 2(M−1), taking h = ceil(M^(3/4)) gives
k² ≤ M + O(M^(3/4)). In particular every weak Sidon subset of [M]
has size at most √M + O(M^(1/4)), with an absolute implicit constant.

## Extensions with few conflicts

Set J = 16384, λ_j = 2^(12+j) for 0 ≤ j < J, Λ = λ_(J−1), and
K = 32768 Λ. Fix 0 < δ < min(1/16, 1/(16Λ)). Let
k = ceil((1−3δ/4)√M) and suppose S is a weak Sidon subset of size k.
Put w_j = floor(λ_j δ M). The following estimates hold for all
sufficiently large M depending on δ, uniformly over S.

**Window estimates.** For each j, every interval I of w_j consecutive
integers in [M] contains between w_j/(2√M) and 2w_j/√M elements of S.
There are at most 128 w_j²/M integers d in [w_j,2w_j−1] with r(d)=0.

For the first estimate, set h = floor(δ M). The preceding second-moment
bound implies

    Σ_t (F_h(t) − hk/L_h)^2 ≤ h²(1 − k²/L_h) + 3hk ≤ 4δh².

Indeed k²/M ≥ 1−3δ/2, h ≤ δM, and 3k/h ≤ δ for sufficiently large M.
Sum the counts over windows wholly inside I for a lower bound on
h|S ∩ I| and over windows intersecting I for an upper bound. If I has
length w, those sums contain w−h+1 and w+h−1 terms respectively, all
within the available range of starts. For any collection of v windows
its sum differs from vhk/L_h by at most 2h√(δv). For all sufficiently
large M, h/w ≤ 1/2048, δM/w ≤ 1/2048, and
0.8 ≤ k√M/L_h ≤ 1.1. After dividing by h, these bounds establish the
claimed estimates.

For the missing differences, use H = 4w_j. Write U_H for the sum of
a_H(d) over missing nonzero signed differences. The repeated-difference
bound and the lower window second moment give

    U_H ≤ H² − Σ_{d≠0} a_H(d)r(d) + 2Hk
        ≤ H²(1 − k²/L_H) + 3Hk
        ≤ H²(2δ + H/M) + 3Hk.

Each missing d in the specified interval contributes at least 2w_j.
The quotient is at most 8w_j(2δ + 4w_j/M) + 6k, which is less than
128w_j²/M for sufficiently large M since w_j ≥ δM and
k = O(√M). The same estimate holds for the corresponding negative
differences, since r(d) = r(−d).

**Extension bound.** For x ∉ S, a conflict at x is a triple of distinct
elements of S that, together with x, forms two different unordered pairs
of equal sum. At most Kδ√M elements of [M] outside S have fewer than
T/3 conflicts, where T = w_0/(8√M).

For each x let P_x = {s ∈ S : 2s−x ∈ S}. If x ≠ y then
|P_x ∩ P_y| ≤ 2, since a common s gives an ordered pair
(2s−x,2s−y) of fixed nonzero difference y−x, and the map is injective.
If b distinct x have |P_x| ≥ T, Cauchy–Schwarz applied to the counts of
these x at each s, followed by this intersection bound, gives
b²T²/k ≤ bk + 2b². Thus b ≤ k²/(T²−2k) if b > 0, which is O(1) as
M tends to infinity with δ fixed.

Discard those exceptional x. Consider a set B of remaining elements
with fewer than T/3 conflicts, lying in the first half of [M]. For each
x ∈ B and band j, examine s ∈ S with s−x ∈ [w_j,2w_j−1]. This interval
of possible s lies in [M] since 2w_j ≤ M/8. If x−s = u−v for
(u,v) ∈ S², then x+v = s+u. The only overlap possible between
s and (u,v) is u=s, in which case s ∈ P_x. Each nonoverlapping match
gives a conflict triple containing s, and each triple accounts for
at most three choices of s. At most T choices arise from conflicts and
at most T from P_x. The window lower bound therefore gives at least
w_j/(2√M)−2T ≥ w_j/(4√M) choices with r(x−s)=0.

Write b = |B|. For each missing negative d in this band let n_d count
the pairs (x,s) of difference d with x ∈ B and s ∈ S. Let X_j = Σ n_d
in that band. The window bounds show
w_j b/(4√M) ≤ X_j ≤ 2w_j b/√M. If b>0, the missing-difference bound
and Cauchy–Schwarz give

    D_j := Σ n_d(n_d−1) ≥ X_j²/(128w_j²/M) − X_j
                      ≥ b²/2048 − 2w_j b/√M.

The D_j count ordered pairs of different representations of the same
cross difference. Such a pair has x ≠ y in B and produces an ordered
pair (s,t) from S with s−t=x−y. For each ordered (x,y) at most two
(s,t) are possible, across all bands together, since the bands are
disjoint. Thus Σ_j D_j ≤ 2b(b−1). If b ≥ 8192Λδ√M, every
D_j ≥ b²/4096, and their sum is at least 4b², a contradiction.
The second half of [M] obeys the same bound by reflection x ↦ M+1−x,
which preserves both conflicts and the condition on P_x.
Adding the two halves and O(1) exceptional elements proves the
extension bound for sufficiently large M.

## Sparse fingerprints and containers

Fix x outside S. Each y ∈ S occurs in at most three conflict triples
at x. If x and y are paired in the equality, the other distinct pair
has a prescribed sum and there is at most one. If they are on opposite
sides, write x+u = y+v. The ordered pair (v,u) has fixed nonzero
difference x−y, so there are at most two possibilities. In particular,
if there are at least T/3 conflicts at x, greedily taking disjoint
triples gives at least T/27 disjoint triples: choosing one removes
at most nine triples, including itself.

Sample R ⊆ S independently with probability p = M^(−1/12) for each
element. For such x the probability that R contains none of its
conflict triples is at most exp(−p³T/27). By a union bound over at most
M values of x, this tends to zero, since T is a fixed positive
constant times √M up to rounding. By Markov's inequality,
Pr(|R|>2pk) ≤ 1/2. Thus there is an R with |R|≤2pk that detects every
x outside S having at least T/3 conflicts. For any R define C(R) to
be the set of all x in [M] for which there are no three distinct
elements of R that together with x form four distinct elements with
two equal pair sums. Since S is weak Sidon, S ⊆ C(R). For the R just
constructed, |C(R)| ≤ k+Kδ√M. Retain only containers with sizes between
k and k+Kδ√M. The number retained is at most the number of subsets of
size at most floor(2pk), which is exp(O(M^(5/12) log M)) = exp(o(√M)).
Every weak Sidon k-set is in a retained container.

## Independent deletion

**Deletion bound.** Let H be a finite hypergraph with nonempty edges
of size at most four and minimum hitting-set size τ. Delete each
vertex independently with probability δ; write D for the deleted set
and τ_D for the minimum hitting-set size of the remaining induced
hypergraph. For any a>0, if τ<a then Pr(τ−τ_D≥a)=0, and otherwise
Pr(τ−τ_D≥a) ≤ 8^τ δ^a.

Fix a total order of the edges. Construct a tree to depth τ by always
taking the first edge disjoint from the labels already chosen on the
path and branching on its vertices. At depth less than τ there is
such an edge, and each path has distinct vertex labels. If T' is a
minimum hitting set after deletion, D ∪ T' hits all original edges.
A path of length τ can be chosen from D ∪ T' and has at least
τ−|T'| labels in D. There are at most 4^τ paths. For a fixed path the
event of at least a deletions implies that one of its at most 2^τ
subsets of size ceil(a) was deleted, an event of probability at most
δ^a for each subset. The bound follows.

Now choose δ = 2^(−64K), satisfying the preceding restrictions, and
take M = ceil(N/(1−δ−δ²)). Keep each element of [M] with probability
1−δ independently, forming A₀. The expected size is at least
N+δ²M, so Hoeffding's inequality gives
Pr(|A₀|<N) ≤ exp(−2δ⁴M).

For any retained container C whose largest weak Sidon subset has
size α<k, deletions cannot create a weak Sidon k-set. Otherwise put
a hyperedge on each four-element subset of C with equal pair sums.
The independent sets are exactly the weak Sidon subsets, so the
minimum hitting-set size τ satisfies τ=|C|−α ≤ Kδ√M. If D is the
deleted set within C, the largest weak Sidon subset after deletion
has size α−|D|+τ−τ_D. The deletion bound with a=δ√M/16 gives

    Pr(τ−τ_D ≥ δ√M/16) ≤ exp(−(log 2)Kδ√M),

where the probability is zero when τ<a. Also |D| has mean δ|C|≥δk.
Since δ<1/16, this mean exceeds (7/8)δ√M by at least
δ√M/16. Hoeffding's inequality for the |C| Bernoulli trials gives

    Pr(|D| < (7/8)δ√M) ≤ exp(−2(δ√M/16)²/|C|).

As |C| ≤ k+Kδ√M = O(√M), this is exp(−c√M) for some constant c>0.
Outside those two events, the post-deletion maximum is at most

    √M + O(M^(1/4)) − (13/16)δ√M < k

for large M. A union bound over exp(o(√M)) containers shows that with
probability tending to one there is no weak Sidon k-set in A₀.
Together with the size bound this yields an A₀ of size at least N
with the required avoidance, and any N-element subset inherits it.

Finally set ε = δ/8. For δ≤1/16 one has
√(1−δ−δ²) ≥ 1−9δ/16, by squaring and comparing. Since
N/M tends to 1−δ−δ²,

    lim_(N→∞) (1−ε)√(N/M)
      ≥ (1−δ/8)(1−9δ/16) > 1−3δ/4.

Thus k ≤ (1−ε)√N for all sufficiently large N. The constructed set
has no weak Sidon k-subset and hence none of size at least
(1−ε)√N. In a cover, intersect each member with the constructed set
and sum the cardinalities. Each intersection has fewer than
(1−ε)√N elements, which gives the claimed lower bound on the number
of members.
