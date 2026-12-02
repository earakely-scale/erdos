# Smaller containers for near-extremal Sidon sets

Write [M] for {1,…,M}. A Sidon set has distinct sums for distinct
unordered pairs, with repeated summands allowed. In particular, each
nonzero ordered difference determines at most one ordered pair. Indeed,
a − b = c − d gives a + d = c + b, and the alternative to a = c and
b = d would give a = b.

**Theorem.** Let 0 < τ ≤ 1/1001 and let M be an integer with
√M ≥ 10⁵/τ². There is a family of at most
exp(O_τ(M^(1/3)(log M)^(4/3))) subsets of [M], each of size at most
(1 + 3600τ)√M, that contains every Sidon subset of [M] of size at least
(1 − τ)√M. Here containment means that a single member of the family
contains the whole Sidon set.

This proves STAB(1/1001, 3600) in the task's notation. The proof uses
Phal and Gemini's sliding-window, missing-difference and fingerprint
strategy. It uses the short-window variance directly against the two
boundary profiles in a single inner product, and against a tent weight
for the local lower bound. The mixed second moment counts its diagonal
with the same weights as its first moment, which removes the need for a
separate local upper bound. The boundary term 1/6 remains. The disjoint
boundary profiles allow the long window to be almost M/2.
[Phal–Gemini, paper §§3–4, especially the lemmas on sub-interval uniformity, weighted missing differences, and degree-one containers](https://github.com/shubhamphal/erdos-530/tree/42a01f6).

The theorem and the percolation corollary below are paper proofs.
The constants can be checked offline from the repository root with
`python3 experiments/erdos530/upper-stability/check_constants.py`.
The source used for comparison was the operator's offline copy of the
Phal–Gemini paper. A broader literature check was unavailable.

## Short-window variance

Fix a Sidon set S of size k = ceil((1 − τ)√M). This gives
(1 − τ)√M ≤ k ≤ √M because τ√M ≥ 1. Set

    L = floor(τM/100),   h = floor(500τM),   q = h/M.

The hypotheses give τM ≥ 10⁴, L ≥ τM/200, h ≥ 1000,
499τ ≤ q ≤ 500τ, and 2h + L < M, since (1000 + 1/100)τ < 1.
In particular L/h ≤ 1/(100·499).

For an integer w ≥ 1 write s_w(t) = |S ∩ [t,t+w−1]|, with t
ranging from 2−w to M. Each element is in w windows, and two elements
of positive difference d < w occur together in w−d windows.
With D the positive differences of S, this gives

    Σ_t s_w(t) = wk,
    Σ_t s_w(t)² = wk + 2 Σ_{1≤d<w, d∈D} (w−d) ≤ wk + w².

For w = L, put u_t = s_L(t), ρ = k/(M+L−1), and
V = Σ_t (u_t−Lρ)². The two moment formulas imply

    V/L² ≤ 1 − k²/(M+L−1) + k/L
         ≤ (2 + 1/100)τ + 200/(τ√M)
         ≤ (2 + 1/100 + 1/500)τ < (71/50)² τ.

For the second inequality use k² ≥ (1−2τ)M and L ≤ τM/100.
Also, (1−2τ)/√M ≤ ρ ≤ k/M, since
(1−τ)/(1+τ) ≥ 1−2τ. For any weight vector v on the short-window
starts we have

    |(Σ_t v_t u_t)/L − ρ Σ_t v_t| ≤ (71/50)√(τ Σ_t v_t²).       (1)

## Long-window missing differences

Put s_t = s_h(t), g_t = |[t,t+h−1] ∩ [M]|/h, and
P = Σ_t (1−g_t)s_t. The overlap g is 1 on M−h+1 starts, with
two ramps taking values j/h for 1 ≤ j < h. Thus

    Σ_t g_t² = M − h/3 + 1/(3h).

Let φ(a)=M+1−a. The contribution of each a ∈ S to P is
W(a)+W(φ(a)), where

    W(j) = (h−j)(h−j+1)/(2h)   for 1 ≤ j < h,
    W(j) = 0                  for j ≥ h.

For j ≤ 0, extend W by W(1). To see the contribution formula, a
left ramp whose overlap is [1,u] contributes 1−u/h if u ≥ a, and
summing from u=a to h−1 gives W(a). The right ramp is the reflection.

For 2−L ≤ t ≤ M define
v_t = W(t) + W(M+2−L−t). If a belongs to the short window
[t,t+L−1], then a ≥ t and φ(a) ≥ M+2−L−t. Monotonicity
of W therefore gives W(a)+W(φ(a)) ≤ v_t. Each a belongs
to L short windows, so P ≤ Σ_t v_t u_t/L.

The two summands of v have disjoint positive supports. The first
vanishes for t ≥ h and the second vanishes for t ≤ M+2−L−h.
The inequality 2h+L < M gives the disjointness. For the first support,
the sum over positive t is (h²−1)/6, by summing
Σ_{j=1}^{h−1} Σ_{u=j}^{h−1}(1−u/h). The squared sum over positive t
is at most h³/20, because

    Σ_{n=1}^{h−1} n²(n+1)²/(4h²) ≤ (∫₁^h z⁴ dz)/(4h²) ≤ h³/20.

On each [n,n+1], expansion gives ∫ z⁴ dz ≥ n²(n+1)².
The additional L−1 terms at nonpositive t each have size at most h/2.
Reflecting gives the same bounds for the other support. Consequently
Σ v_t ≤ h²/3 + Lh and Σ v_t² ≤ h³/10 + Lh²/2. Apply (1) and
ρ ≤ k/M to get

    P/(hk) ≤ q/3 + L/M + (71/50)√(τh)/k · √(1/10 + L/(2h)).    (2)

Now let m = Σ_{1≤d<h, d∉D} (1−d/h). Nonnegativity of
Σ_t (s_t − (hk/M)g_t)² and Σ_t s_t = hk give

    Σ_t s_t² ≥ (hk)²/M · (1 + q/3 − 1/(3hM) − 2P/(hk)).

By the exact second moment with w = h,
2hm = hk + h(h−1) − Σ_t s_t². Substituting (2) and using
0 ≤ 1−k²/M ≤ 2τ, we obtain

    m/(h²/M) ≤ τ/q + 1/6 + L/h
                + (71/50)·√(τ/q)·√(1/10 + L/(2h))/(1−τ)
                + 1/(6h²) + kM/(2h²)
             < 189/1000.                                       (3)

Indeed the right side of the first inequality is at most

    1/499 + 1/6 + 1/(100·499)
      + (71/50)·(1001/1000)·√((1/10 + 1/(200·499))/499)
      + 1/(6·1000²) + 1/(200000·499²),

where the last term uses √M ≥ 10⁵/τ² and q ≥ 499τ. The
rational check for the last strict inequality squares the radical
after moving the other terms to the right.

## Few points with few Sidon violations

For x ∈ [1,ceil(M/2)] define

    F_x = Σ_{1≤d<h, x+d∈S} (1−d/h).

The following short-window weights have support in the interval of
short-window starts. Give start t=x+j−L+1 weight 1−j/h for
L ≤ j < h and weight zero to all other starts. Its whole window
lies in [x+1,x+j] ⊆ [M] because h < M/2. For any a in this
window the weight is at most 1−(a−x)/h. Summation over starts and
division by L therefore gives at most F_x. The weight sum is at
least h/2−L, and the squared weight sum is at most h/3, by
Σ_{j=1}^{h−1}(1−j/h)² = (h−1)(2h−1)/(6h).
Applying (1) gives

    F_x/(h/√M) ≥ (1−2τ)(1/2−L/h) − (71/50)√(τ/(3q))
               > 4621/10000.                                  (4)

For the last inequality, use τ ≤ 1/1001, q ≥ 499τ, and
L/h ≤ 1/(100·499), then square the radical as in (3).

Let R(x) count the ordered triples (a,b,c) ∈ S³ with a+b−c=x.
Call x exceptional if x ∈ [M]∖S and R(x) < h/(10000√M).
Let B consist of the exceptional points in the left half and put
b = |B|. For 1 ≤ d < h set
f(d)=|{(x,a) ∈ B × S : a−x=d}| and w_d=1−d/h.
If d ∈ D, write d=u−v for its unique ordered pair in S².
The pair (x,a) gives a triple (a,v,u) with a+v−u=x. For fixed
x, different d give different triples because a=x+d. With (4)
this gives

    T := Σ_{1≤d<h, d∉D} w_d f(d) ≥ (462/1000)·h b/√M.

In the expansion of f(d)², equal x's force equal a's. The weighted
contribution of these terms on the missing differences is exactly
T. Each ordered pair of distinct x's contributes at most one
solution across all d because a₁−a₂=x₁−x₂ uniquely fixes
(a₁,a₂). The weights are at most one, so weighted Cauchy–Schwarz
on the missing differences gives

    T² ≤ m Σ_{d∉D, 1≤d<h} w_d f(d)² ≤ m(T + b(b−1)).

If b>0 then T>0, and the function t ↦ t²/(t+b²) increases
for t>0. Use a=462/1000 and β=189/1000 in the last inequality
and (3) to obtain

    (a h b/√M)² ≤ β(h²/M)·(a h b/√M + b²),
    b ≤ (βa/(a²−β))·h/√M.

The bound holds for b=0 as well. Reflection preserves Sidon sets and
R(x), and maps the right half outside the left half into the left half.
Thus the entire exceptional set has size at most
2βa h/((a²−β)√M) < 3600τ√M, since h ≤ 500τM and
1000βa/(a²−β) < 3600.

## Fingerprints

For x outside S and the exceptional set, each triple counted by R(x)
gives a subset {a,b,c} of S of size two or three that creates a
Sidon violation when joined with x. In fact c differs from both a
and b because x is outside S. At most 27 triples give one subset.
Each vertex of S belongs to at most two of the subsets for this x.
In the role c it fixes the unordered pair from the sum a+b=x+c.
In either positive role, after swapping a and b if necessary, it
fixes the other two elements by their nonzero ordered difference
x−a. A maximal pairwise disjoint collection of the subsets meets
every subset. Since each of its members has at most three vertices,
each in at most two subsets, the collection has size at least
R(x)/162 ≥ h/(1620000√M).

Set L_* = h/(1620000√M). Include each element of S independently
in a fingerprint U with probability p=min(1,(2 log M/L_*)^(1/3)).
If p<1, the disjoint collection for any x gives probability at most
(1−p³)^{L_*} ≤ M^(-2) that none of its members lies in U. The
union bound for all x gives failure probability at most 1/M.
By Markov's inequality the probability of |U|>2pk is at most 1/2,
so some U of size at most 2pk excludes every such x.
If p=1, U=S excludes them all and has size at most 2pk.

The one-step extension container C(U) is the set of x ∈ [M] such
that U∪{x} is Sidon. Thus S ⊆ C(U) ⊆ S∪{exceptional points}
and |C(U)| ≤ (1+3600τ)√M. Take the family of these containers
over all U ⊆ [M] with |U| ≤ floor(2p√M), retaining only those
obeying the size bound. Since h ≥ 499τM, the fingerprint size
is O_τ(M^(1/3)(log M)^(1/3)), and the sum of the binomial
coefficients counting fingerprints is at most
exp(O_τ(M^(1/3)(log M)^(4/3))). Finally, a larger Sidon set S'
contains a k-element seed S. The U found for S also lies in S',
so every x ∈ S' belongs to C(U). This proves the covering claim
for the full range of sizes.

## A stronger asymptotic upper bound for #530

**Corollary.** For all sufficiently large N there is an N-element
subset of [2N] whose Sidon subsets all have size strictly below
(1−2^(-8027))√N. In particular the same coefficient bounds the
limsup of the guaranteed Sidon size divided by √N.

Use δ=2^(-8020), τ=33δ/64 and keep each point of [M]
independently with probability 1−δ. Apply the theorem with this
fixed τ, and set B₀=3600·33/64. Each container has size
n ≤ (1+B₀δ)√M. The aim is to bound the probability it retains a
Sidon subset of size at least (1−τ)√M by exp(−Ω_δ(√M)).

If n < (1−τ)√M, the event is impossible. For all remaining
containers, the number |D| of deleted points in the container is
at least (63/64)δn except with probability exp(−Ω_δ(√M)),
by the binomial lower-tail bound. For instance the paper's
finite-probability lemma gives exp(−(δ/64)² n/4).
If n ≤ (1+δ/4)√M and |D| ≥ (63/64)δn, the number of survivors
is at most (1−47δ/64)√M < (1−τ)√M.

Suppose now n > (1+δ/4)√M. Form the hypergraph on the container
whose edges are the supports of equal-sum violations. Its rank
is at most four and its independent sets are the Sidon subsets.
Every transversal has size at least
t = n − floor(√M+2M^(1/4)), by Phal–Gemini's window bound.
For sufficiently large M, we have 2M^(1/4) ≤ (δ/256)√M, so
t ≥ (1/4−1/256)δ√M > 0. Also t ≤ B₀δ√M.

If |D| ≥ (63/64)δn and a Sidon subset of the proposed size survives,
the remaining hypergraph has a transversal of size at most

    s = floor(n − (63/64)δn − (1−τ)√M).

For s<0 the event is impossible. Otherwise,

    t − s ≥ (63/64)δn − (τ+δ/256)√M
          ≥ (119/256)δ√M ≥ t/4000,

using 4000·119/256 > B₀. The transcript bound with rank four and
ε=1/4000 gives probability at most
[4(4000eδ)^(1/4000)]^t for this drop. Since 4000e < 2^14, the
base is at most 2^(-6/4000). This proves the required exponential
decay, including the small-probability event for |D|.
[Phal–Gemini, finite-probability, window and hitting-set transcript lemmas in §§2–3](https://github.com/shubhamphal/erdos-530/tree/42a01f6).

The union bound over exp(o(√M)) containers shows that the
probability of retaining any Sidon set of size at least
(1−τ)√M tends to zero. Take M=floor(N/(1−δ−δ²)), which is
at most 2N. The expected size of the retained set exceeds N by
Ω_δ(N), and its variance is at most M, so Chebyshev's inequality
shows that it has size at least N with probability tending to one.
Trim to N points. With c = 1−δ/128, we have
c²(1−δ−δ²) ≥ 1−65δ/64−δ² > (1−33δ/64)², because δ<1/128.
Since N ≥ (1−δ−δ²)M, this implies
c√N > (1−τ)√M. The trimmed set has no Sidon subset of size
at least that smaller threshold, proving the corollary.

The deletion step uses the rank-four transcript bound. The coefficient
and deficit range proved here still leave a gap to the task's target
regime of percent-level deficits.
