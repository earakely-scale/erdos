# Random vertex deletion and transversal number

Let \(H\) be a finite hypergraph with nonempty edges. Write \(\tau(H)\)
for the minimum size of a transversal, a set meeting every edge. In
\(H_D=H[V\setminus D]\), discard each edge meeting \(D\). Each vertex
belongs to \(D\) independently with probability \(\delta\).

## The rank-only expectation bound fails

**Theorem.** For either \(s=1\) or \(s=2\), there is a family of
\((2+s)\)-uniform hypergraphs \(H_q\) and probabilities \(\delta_q>0\)
with
\[
\frac{\mathbb E[\tau(H_q)-\tau((H_q)_D)]}{\delta_q\,\tau(H_q)}
\ \longrightarrow\ \infty.
\]
Consequently H(3) and H(4) fail. The ratio is already unbounded on
rank-four conflict hypergraphs of finite sets of positive integers.

*Proof of the hypergraph statement.* Take a core of \(q\ge2\) vertices.
For every pair \(P\) of core vertices add \(s\) private vertices
\(L_P\) and the single edge \(P\cup L_P\). The private sets are disjoint
and avoid the core. Thus \(n=q+s\binom q2\).

A transversal omitting \(k\) core vertices needs a private vertex
for every pair among the omitted vertices. Its size is at least
\(q-k+\binom k2\ge q-1\), since \(\binom k2\ge k-1\) for
all integers \(k\ge0\). All but one core vertex form a transversal,
so \(\tau=q-1\). Every core vertex belongs to some such minimum
transversal. Each private vertex in \(L_P\) belongs to the minimum
transversal given by that vertex and the \(q-2\) core vertices
outside \(P\).

Deleting one vertex in a minimum transversal lowers \(\tau\) by
one. Removing it from that transversal gives the upper bound
\(\tau-1\) for the new value, and adding it to any surviving
transversal gives the lower bound \(\tau-1\). In general the drop is
nonnegative, because restricting any original transversal to the
surviving vertices still hits every surviving edge. The event of
exactly one deletion therefore gives
\[
\mathbb E[\tau(H_q)-\tau((H_q)_D)]\ \ge\ n\delta(1-\delta)^{n-1}.
\]
Set \(\delta_q=1/(2n)\). By Bernoulli's inequality,
\((1-\delta_q)^{n-1}\ge1-(n-1)/(2n)>1/2\). The ratio in the theorem
is therefore at least \(n/[2(q-1)]\ge sq/4\).

For a fixed hypergraph the derivative at \(\delta=0\) is the
number of vertices in the union of the minimum transversals.
Indeed the drop on a singleton deletion is at most one, and
if it equals one the minimum surviving transversal, together
with the deleted vertex, is a minimum original transversal.
Terms for deletion sets of size at least two have zero derivative
at zero. For this family the union is all of \(V\), so its size
divided by \(\tau\) is \(n/(q-1)\). This explains the failure in
the proposal's single-deletion evidence.

The construction for \(s=1\) is the complete-graph expansion in
Jobson, Kézdy and Lehel's proof of Corollary 5, which also discusses
the union of minimum transversals in Lemma 3. We use their
construction for the random-deletion inequality.
[*Eckhoff’s problem on convex sets in the plane*](https://doi.org/10.37236/9978).

## Realization by Sidon conflicts

*Proof of the last assertion of the theorem.* A strong Sidon set here
has distinct sums for distinct unordered pairs, including repeated
summands. A conflict edge is the support of an equality between two
such pairs.

First work with integer vectors with independent coordinate basis
\(b_1,\ldots,b_q\) and \(a_{ij}\) for \(1\le i<j\le q\).
Use the \(b_i\) as core vertices. For the pair \(i<j\), use
\(a_{ij}\) and \(a_{ij}+b_i-b_j\) as private vertices. Write
\(B\) for the core, \(S\) for all private vertices and \(C=B\cup S\).

In a pair-sum equality the anchor coordinates determine the multiset
of anchors of the private summands. With zero private summands the
basis coordinates determine both core summands. With one private
summand the anchor is fixed, say \(a_{ij}\). Using the same private
vertex on both sides forces matching core summands. Using different
private vertices gives, up to swapping sides, exactly
\[
a_{ij}+b_i=(a_{ij}+b_i-b_j)+b_j,
\]
because the difference \(b_i-b_j\) uniquely specifies the ordered
core pair. With two private summands and the same anchor twice, the
coefficient of \(b_i-b_j\) in the residual sum is the number of
shifted vertices used and determines the pair, including its
multiplicities. With two distinct anchors the two shifts are linearly
independent: each has exactly two nonzero coordinates and their
supports are distinct. Their coefficients therefore determine the
private pair. This exhausts all sum equalities and shows \(S\) is Sidon.

Map the ordered basis to consecutive powers of \(8\), with all core
coordinates below all anchor coordinates. Every point maps to a
positive integer. A difference of two pair sums has coordinate
magnitudes at most \(4\). If its highest nonzero coordinate is at
position \(h\), the contribution below it has absolute value at most
\(4(8^h-1)/7<8^h\). Thus integer pair sums agree exactly when their
vector sums agree. The same argument applies to differences of
individual points and gives injectivity. The integer conflict
hypergraph has precisely the edges above, the case \(s=2\).

**Scope of the Sidon result.** The construction gives a Sidon
\(S\subseteq C\) with every conflict meeting \(B\) and
\(|B|/|S|=1/(q-1)\). It leaves open the expectation estimate for the
actual Phal–Gemini containers. The power-of-eight embedding has an
interval length exponential in \(q^2\), so \(S\) is far below the
required near-\(\sqrt M\) scale. At the probabilities used in the
proof the small core also fails to give \(|B|\le K\delta_q\sqrt M\)
at the hypothesized \(\sqrt M\asymp |S|\) scale. The remaining question
is whether the near-extremal interval geometry and the window-defined
extension set in that argument control the expected drop. The
preprint source was inaccessible during this turn. The container
parameters here come from the task description, and the counterexample
proof above is independent of the preprint.
[Phal–Gemini preprint repository](https://github.com/shubhamphal/erdos-530/tree/42a01f6).

## Offline verification

Run from the repository root with Python 3.10 or later.

```sh
python3 experiments/erdos530/hypergraph-deletion/check.py
```

The checker tabulates the transversal number for each retained vertex
mask \(R\) in increasing mask order. If no edge survives, the value
is zero. Otherwise, choosing a surviving edge \(e\), at least one
vertex \(v\in e\) belongs to any transversal, and adding \(v\) to a
transversal on \(R\setminus\{v\}\) hits every edge lost in this step.
The exact recurrence is \(1+\min_{v\in e}\tau(H[R\setminus\{v\}])\).
The script groups counts by number of deletions and drop, then
computes their exact rational probabilities at \(\delta=1/20\).
It checks the singleton lower bound and verifies the positive-integer
Sidon realization by enumerating unordered pair sums for \(2\le q\le8\).

The seeded hill-climb separately maximizes the normalized singleton
count and the normalized expected drop at \(\delta=1/20\) on ten
vertices, with rank cap three or four. It greedily toggles one edge
at a time and uses both a random and a complete-graph-expansion start.
These are heuristic maxima over the visited hypergraphs. For rank cap
three the best scores were \(10/3\) and approximately \(2.942158\).
For rank cap four they were \(10/3\) and approximately \(2.995732\).
The separate rank-four expansion on sixteen vertices gave approximately
\(4.161712\). The checker prints the exact ratios and the maximizing
edge bitmasks found by each search.

The results above are paper proofs and offline computations.
