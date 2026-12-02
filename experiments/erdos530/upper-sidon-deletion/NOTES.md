# Random deletion in Sidon containers

For every integer \(N\ge 2^{7{,}300{,}880}\), there is an \(N\)-element
subset of \([1,2N]\) whose largest Sidon subset has size strictly less than
\((1-2^{-260739})\sqrt N\). The proof uses the Phal–Gemini transcript
lemma and the unrounded size estimate from their container proof, with
separate parameters for the container deficit and the deletion
probability. Their margin is \(2^{-1{,}050{,}004}\).

The transcript gives a uniform expectation error of order
\(K\delta\sqrt M/\log(1/\delta)\), plus \(O(M^{1/4}+1)\). I obtain the
requested \(O(K\delta^2\sqrt M)\) error, plus the finite-size term from
the Sidon bound, when the container has Sidon support modulo an integer.
For general Phal–Gemini containers that stronger estimate remains open.
The earlier obstruction can satisfy the cardinality and representation
conditions simultaneously when the interval length condition is dropped.

These are paper proofs. The arithmetic and finite examples have an
exact offline checker. The source is Phal–Gemini, *An Upper Bound Below
\(\sqrt N\) for Guaranteed Sidon Subsets of \(N\)-Element Sets*,
especially §§4–6, checked in the offline TeX copy.
[Phal–Gemini preprint](https://github.com/shubhamphal/erdos-530/tree/42a01f6).

## From the transcript to an expectation

Write \(\alpha(C)\) for the maximum cardinality of a Sidon subset of
\(C\). The conflict hypergraph \(H\) of \(C\) has one edge for the support
of each equality of sums of distinct unordered pairs, with repeated
summands allowed. It has rank at most four. Write \(\tau=\tau(H)\) for
its minimum transversal size, so \(\alpha(C)=|C|-\tau\). For a deletion
set \(D\), let \(H_D=H[C\setminus D]\) be the induced hypergraph. If
\(D\) is formed by independent deletions of probability \(\delta\),
the size \(X=\alpha(C\setminus D)\) satisfies
\[
 \mathbb E X=(1-\delta)|C|-\tau+\mathbb E[\tau-\tau(H_D)].
\]

For \(C=S\sqcup B\) with \(S\) Sidon, the maximum exchange gain
over Sidon subsets of \(C\setminus D\) is \(X-|S\setminus D|\).
Indeed, for each candidate the gain is the number of retained
\(B\)-points used minus the number of retained \(S\)-points omitted.
The expected gain above the retained \(S\) is therefore
\((1-\delta)(\alpha(C)-|S|)+\mathbb E[\tau-\tau(H_D)]-\delta\tau\).
The first term allows for improving on the original \(S\) before
percolation.

**Proposition.** Suppose \(0<\delta<\varepsilon<1\) and
\(4(e\delta/\varepsilon)^\varepsilon\le 2^{-1/R}\) for \(R>0\). Then
\[
 \mathbb E[\tau-\tau(H_D)]\le\varepsilon\tau+\tau 2^{-\tau/R}
 \le\varepsilon\tau+2R.
\]
Consequently, for \(C\subseteq[1,M]\), \(m=\sqrt M\), and
\(|C|\le(1+K\delta)m\),
\[
 \mathbb E X\le (1-\delta)m+(\varepsilon-\delta)K\delta m
                    +2M^{1/4}+2R. \tag{1}
\]

*Proof.* Restricting a transversal to the surviving vertices shows
\(0\le\tau-\tau(H_D)\le\tau\). For \(\tau>0\), put
\(s=\tau-\lceil\varepsilon\tau\rceil\), so \(0\le s<\tau\).
The paper's dimension-free transcript lemma (§4) bounds the
probability that a surviving transversal has size at most \(s\) by
\([4(e\delta/\varepsilon)^\varepsilon]^\tau\). On the complementary
event the drop is less than \(\varepsilon\tau\). This proves the first
bound, including \(\tau=0\) directly. The inequality
\(u e^{-u}\le1\) with \(u=\tau\log 2/R\) and \(\log 2>1/2\)
gives the additive term \(2R\). Substitution gives
\(\mathbb E X\le(1-\varepsilon)\alpha(C)+(\varepsilon-\delta)|C|+2R\).
Use the paper's Erdős–Turán bound (§4)
\(\alpha(C)\le m+2M^{1/4}\) to obtain (1). \(\square\)

For instance, if \(L=\log_2(1/\delta)\ge16\), take
\(\varepsilon=4/L\) and \(R=1\). Since \(ex\le 2^x\) for \(x\ge4\)
(by \(4e<16\) and monotonicity of \(2^x/x\) there), we have
\(\log_2(4(e\delta/\varepsilon)^\varepsilon)\le-1\).
Also \(\delta<4/L\) since \(L2^{-L}\) decreases for \(L\ge16\).
This gives an explicit \(4K\delta m/L+2M^{1/4}+2\) upper bound on the
error above \((1-\delta)m\).

**Tail from a mean gap.** For any \(C\), if
\(\mathbb E X\le b-g\) with \(0<g\le b\) and \(b\) a positive integer,
then
\[
 \Pr[X\ge b]\le \frac{2b}{g}\exp\!\left(-\frac{g^2}{16b}\right). \tag{2}
\]
Indeed, changing one retention bit changes \(X\) by at most one.
The retained vertices of a Sidon set of size \(b\) certify \(X\ge b\).
In the certifiable, 1-Lipschitz product-space form of Talagrand's
inequality (Alon–Spencer §7.7, as stated in the task), take
\(t=g/(2\sqrt b)\). Markov gives
\(\Pr[X\le b-g/2]\ge 1-(b-g)/(b-g/2)=g/(2b-g)\ge g/(2b)\).
Inserting this lower bound proves (2).

## Explicit margin with the existing container proof

**Container input.** Fix \(0<\sigma<10^{-6}\), let \(d_c=8\sigma/5\),
and suppose \(M\ge 2^{300}d_c^{-28}\). There is a family of at most
\(\exp(1024\, d_c^{-1/3}M^{5/12})\) one-step extension sets
\(C_1(T)=\{x\in[1,M]:T\cup\{x\}\text{ is Sidon}\}\) covering all
Sidon \(S\subseteq[1,M]\) of size \(k_0=\lceil(1-\sigma)m\rceil\),
with container size at most
\[
 \left(1+\frac{1050}{29}\,3600\sigma\right)m. \tag{3}
\]

*Parameter check in Phal–Gemini §5.* Use the paper's deficit
\(\tau=\sigma\), \(\eta=3600\sigma\), \(\varepsilon_0=\eta/200\),
and use \(d_c\) wherever that section writes \(\delta\). The
uses of the fixed numerical exponent in §5 are the initial
range checks. Since \(d_c<1\) and \(\sigma=5d_c/8\), the size
hypothesis gives \(\sigma M\ge 10^{10}\),
\(\sigma^2\sqrt M\ge 10^5\), \(2/M<10^{-10}\eta\), and
\(\sigma\sqrt M>1\). Also \(\eta<3600\cdot 10^{-6}<1/4\).
Thus the floor and ceiling bounds (R1)–(R3) hold, including
\(\lfloor\eta M\rfloor\ge10^{13}\) from
\(\eta M=3600\sigma M\ge 3600\cdot10^{10}\).
These ranges, \(\sigma<10^{-6}\), and the ratios \(h_0\le\sigma M\),
\(h\le\eta M\), and \(\eta/\sigma=3600\) give the hypotheses used
through the interval uniformity, missing differences, and
low-representation exceptional set proofs. In the last proof,
the bound before rounding is \(|B(S)|\le(1050/29)\eta m\).

In the fingerprint proof take
\(q_M^3=324\log M/(\varepsilon_0 m)=144\log M/(5d_c m)\).
The paper's check \(q_M^3<2^{9-525/4}d_c^{45/4}<1\) uses only the
size hypothesis and \(d_c<1\). Its disjoint-witness and Markov
estimates give \(T\subseteq S\) of size at most
\(\lfloor2q_M m\rfloor\) with \(S\subseteq C_1(T)\subseteq S\cup B(S)\).
Since \(k_0<m\), this provides (3). Counting the same fingerprints
and filtering them by (3) gives the stated family bound. \(\square\)

**Theorem.** Let \(\delta=2^{-260720}\),
\(a=1/2+2^{-18}\), \(\gamma=2^{-20}\), \(K=65174\),
\(R=130350\), \(\varepsilon=1/R\), and \(c=1-2^{-19}\delta\).
For every integer \(N\ge 2^{720}\delta^{-28}=2^{7{,}300{,}880}\)
there exists an \(N\)-element \(A_N\subseteq[1,2N]\) with
\(\alpha(A_N)<c\sqrt N\).

*Proof.* Take \(M=\lfloor N/(1-\delta-\delta^2)\rfloor\).
Then \(N\le M\le2N\). The container input applies with
\(\sigma=a\delta\) since \(\sigma<10^{-6}\), \(d_c>\delta/2\), and
\(M\ge2^{720}\delta^{-28}\ge2^{300}d_c^{-28}\).
The following inequalities use rational arithmetic:
\[
 \frac{1050}{29}\,3600 a<K,\qquad
 1-a-\frac K R>2\gamma,\qquad 3R<2^{19}.
\]
Since \(e<3\) and \(260720=2R+20\),
\[
 4(eR\delta)^{1/R} < 4(2^{19-260720})^{1/R}=2^{-1/R}.
\]
Also \(\delta<1/R\). In (1), \(2M^{1/4}+2R\le\gamma\delta m\).
Indeed, \(M^{1/4}\ge 2^{180}\delta^{-7}\ge4/(\gamma\delta)\),
and \(m\ge2^{360}\delta^{-14}\) gives \(2R\le\gamma\delta m/2\).
Together these bounds yield
\[
 \mathbb E X\le (1-a\delta)m-\gamma\delta m
               \le k_0-\gamma\delta m.
\]
Since \(m/2\le k_0\le m\), (2) gives
\[
 \Pr[X\ge k_0]\le \frac{2}{\gamma\delta}
                        \exp(-2^{-44}\delta^2m).
\]
The logarithm of the container count is at most
\(2048\,\delta^{-1/3}M^{5/12}\le2^{-49}\delta^2 m\), by
\(M^{1/12}\ge2^{60}\delta^{-7/3}\). By the union bound, the
probability of any retained Sidon set of size \(k_0\) is at most
\[
 2^{21}\delta^{-1}\exp(-2^{-45}\delta^2 m)<1/4.
\]
For the final inequality, \(2^{-45}\delta^2 m\ge2^{315}\),
whereas \(\log(4\cdot2^{21}\delta^{-1})=(260720+23)\log 2<2^{19}\).

Retain independently in \([1,M]\) with probability \(1-\delta\),
forming \(A\). As \(M>N/(1-\delta-\delta^2)-1\),
\(\mathbb E|A|-N>\delta^2N-1\ge\delta^2 N/2\).
Its variance is at most \(2N\delta\), hence
\(\Pr[|A|<N]\le8/(\delta^3 N)<1/4\).
There is therefore an outcome with at least \(N\) vertices and no
Sidon subset of size \(k_0\). To compare the thresholds, put
\(b_0=2^{-19}\). Expanding and using \(a<1\) gives
\[
 (1-b_0\delta)^2(1-\delta-\delta^2)-(1-a\delta)^2
 \ge (2a-1-2b_0)\delta-2\delta^2
 =2^{-18}\delta-2\delta^2>0 .
\]
Since \(M(1-\delta-\delta^2)\le N\), it follows that
\(c\sqrt N>(1-a\delta)m\). An \(N\)-element subset \(A_N\) of the
chosen \(A\) has \(\alpha(A_N)\le k_0-1<(1-a\delta)m<c\sqrt N\).
\(\square\)

## Polynomial error for containers supported on modular Sidon sets

**Theorem.** Suppose the image of a finite \(C\subseteq\mathbb Z\)
modulo \(v\ge1\) is a Sidon set in \(\mathbb Z/v\mathbb Z\), with
repeated summands allowed. Let \(S\subseteq C\) meet each residue class
at most once and put \(B=C\setminus S\). Then
\[
 \mathbb E X\le(1-\delta)\alpha(C)+2\delta |B| .
 \tag{4}
\]
Every minimum transversal is contained in the union of the residue
classes that contain at least two elements of \(C\). In particular, the
union of all minimum transversals has size at most \(2|B|\).

*Proof.* Let \(U\) be the union of those classes within \(C\).
A conflict projects to two pairs with the same multiset of residues.
If the projected pair uses distinct residues and one of their
classes is a singleton, the same integer from that class appears
in both integer sums. Cancelling gives equality of the other
summands, so there is no conflict. If the projected pair repeats a
residue, all summands belong to that residue class, which must have
at least two elements for the pairs to be distinct. Thus all conflict
edges are contained in \(U\). A class of size \(j\ge2\) contributes at
least \(j-1\) points to \(B\) and \(j\le2(j-1)\) points to \(U\).
This gives \(|U|\le2|B|\). A minimum transversal cannot contain a
vertex outside \(U\), as it hits no edge. For any deletion \(D\),
adjoining \(D\cap U\) to a surviving minimum transversal hits every
original edge. Thus \(\tau-\tau(H_D)\le |D\cap U|\). Its expectation
is at most \(\delta|U|\). Using the identity preceding (1) and
\(|C|\ge\alpha(C)\) proves (4). \(\square\)

This includes the construction that starts with an integer
representative for each element of a cyclic Sidon set and adds
translated copies of some representatives by the modulus. It permits
different numbers of copies and gaps in different classes. In the
case of at most two copies per class, the entire distribution of
\(\alpha\) has a direct description. Write \(f\) for the number of
classes, \(q\) for the number of double classes, and \(q_d\) for the
number of double classes whose gap is \(d>0\). Distinct classes
conflict exactly when their two gaps are equal and all four
points survive. Indeed, by equality of projected residue pairs,
the integer summands can only switch within their own class, and
switching both preserves the sum exactly when one switch increases
it by the same amount that the other decreases it. Within a single
double class all three possible sums are distinct. For each
surviving class one can always take one element. For each gap one
can take a second element in at most one of its intact double
classes, independently of the other choices. Consequently the
maximum equals the number of nonempty surviving classes plus the
number of gaps with an intact surviving double class, and
\[
 \mathbb E X=(f-q)(1-\delta)+q(1-\delta^2)
       +\sum_{d:q_d>0}\bigl(1-[1-(1-\delta)^2]^{q_d}\bigr).
\]

If \(C\subseteq[1,M]\) and \(|B|\le K\delta m\), (4) gives the
requested bound with error \(2K\delta^2m+2M^{1/4}\). The last term
is at most \(\delta^2m\) once \(M^{1/4}\ge2\delta^{-2}\).
A covering family satisfying (4) with these parameters would allow
\(\delta=1/(8K)\) at deficit \(\sigma=5\delta/8\). Indeed the
mean is at most \((1-\delta+\delta/4)m+2M^{1/4}\), leaving a gap of
at least \(\delta m/16\) below \(k_0\) for large \(M\).
Then (2) and a family of size \(\exp(o(m))\) give a vanishing upper
bound for the probability that any container retains \(k_0\)
points in a Sidon set. As in the explicit theorem, take
\(M=\lfloor N/(1-\delta-\delta^2)\rfloor\) and
\(c=1-\delta/16\). If \(0<\delta<1/16\), the squared threshold
comparison has lower bound \(\delta/8-2\delta^2>0\).
For \(K=84{,}000\), this conditional argument gives
\(\delta=1/672{,}000\) and \(c=1-1/10{,}752{,}000\).
The condition in (4) has been proved for the described residue-class
structure. The general covering in (3) does not establish that
structure for its one-step extension sets.

## Obstruction with the cardinalities and zero representation counts

**Theorem.** For each integer \(q\ge4\) and \(J\ge1\) there exist
finite sets \(S\subseteq C\) of positive integers and parameters
\(\delta=1/(4q^2)\), \(m=4q^3J\) such that
\[
 |S|=\left\lceil(1-5\delta/8)m\right\rceil,\quad S\text{ Sidon},
 \quad |C\setminus S|\le2\delta m,\quad \alpha(C)=m.
\]
Every \(x\in C\setminus S\) has \(R_S(x)=0\), where \(R_S\)
is the paper's ordered representation count for \(s_1+s_2-s_3=x\).
Nevertheless
\[
 \mathbb E\alpha(C\setminus D)-(1-\delta)m
 \ \ge\ \frac{J}{32}=\frac{q}{8}\delta^2m .
 \tag{5}
\]
In these examples the union of all minimum transversals has size
\(q^2J\), while a minimum transversal has size \((q-1)J\).

*Proof.* Use \(J\) disjoint copies of the rank-four expansion from
the accepted work on t-9c666b0067 (the sibling hypergraph-deletion
notes). Each block has \(q\) core vertices and two private vertices
for each core pair. Its only edges are that pair together with its
private vertices. It has \(q^2\) vertices, transversal size \(q-1\),
and every vertex is in some minimum transversal. Add
\(m-J(q^2-q+1)\) isolated vertices, which is nonnegative.
Thus the maximum independent set size is \(m\). The private
vertices and the isolates form an independent set \(S_0\) of
size \(m-J\). Put \(g=\lfloor5qJ/8\rfloor\). Since \(g\ge J\)
and the number of isolates is at least \(g-J\), remove \(g-J\)
isolates from \(S_0\) to form \(S\). This gives
\(|S|=m-g=\lceil(1-5\delta/8)m\rceil\) and
\(|C\setminus S|=qJ+g-J\le 2qJ=2\delta m\).

For the integer realization use the same base-eight map as
t-9c666b0067 on disjoint coordinate blocks. Each isolate uses its
own singleton block. All vectors have nonzero projection onto
exactly one block. The anchor proof within a block distinguishes
single points and shows that sums of two of its points have
nonzero projection in that block. A sum with two occupied blocks
therefore determines one point in each of those blocks from its
projections. A sum with one occupied block is a sum of two points
from that block. This rules out extra cross-block equalities.
After the base-eight map, highest nonzero coefficients still
dominate the lower places, since every coordinate of a pair-sum
difference has absolute value at most four. Thus the desired
hypergraph is exactly the conflict hypergraph of \(C\). Its
edges each require two core vertices. Hence \(S\cup\{x\}\) is Sidon
for every \(x\in C\setminus S\), which implies \(R_S(x)=0\)
because any such representation would give a conflict.

In each block, if exactly one private vertex and no other block
vertex is deleted, the transversal number drops by one. This
follows from membership of every vertex in a minimum transversal.
The probability of that event is
\[
 q(q-1)\delta(1-\delta)^{q^2-1}
 \ge \tfrac18[1-(q^2-1)\delta] \ge \tfrac{3}{32}.
\]
The drop of each block is nonnegative and the drops add.
Also \(\delta\tau(H)=\delta(q-1)J\le J/16\). By the identity
\(\mathbb E X-(1-\delta)\alpha(C)
=\mathbb E[\tau-\tau(H_D)]-\delta\tau\), (5) follows.
The disjoint-block transversal description gives the asserted union
size. \(\square\)

The nominal \(m\) in (5) fixes the cardinalities. The interval
length of the integer construction grows exponentially in \(m\).
There are more than \(m/2\) isolates on distinct powers of eight,
so this realization does not fit \([1,m^2]\).
Also it only yields \(C\subseteq C_1(T)\) for \(T\subseteq S\) in
an interval containing \(C\), with no equality assertion. Thus
(5) leaves open whether the obstruction can occur in an actual
Phal–Gemini container. It shows why the cardinality bounds and
the small values of \(R_S\) alone cannot give the quadratic error.

One sufficient deterministic condition is the existence of \(W\subseteq C\)
with \(|W|=O(K\delta m)\) and
\(\tau(H[W])\ge\tau(H)-O(K\delta^2m)\). In fact, any transversal
after deletion restricts to one of \(H[W\setminus D]\), and adding
back \(D\cap W\) gives a transversal of \(H[W]\). Thus
\(\tau(H_D)\ge\tau(H[W])-|D\cap W|\), which yields
\[
 \mathbb E[\tau-\tau(H_D)]\le\tau-\tau(H[W])+\delta|W|.
\]
In the modular setting \(W=U\) contains every edge. In the padded
construction, preserving the exact transversal number requires
every block vertex, since deleting even one drops the transversal
number by one.

For a fixed hypergraph one can also express the obstruction at
positive deletion probabilities. Let \(U(H')\) be the union of
its minimum transversals for any induced subhypergraph \(H'\),
and let \(F(p)=\mathbb E_p[\tau-\tau(H_D)]\). Then
\[
 F'(p)=\frac{\mathbb E_p |U(H_D)|}{1-p}\qquad (0\le p<1).
\]
To see this, give each vertex its own deletion probability in
the finite sum defining \(F\). This sum is affine in each such
probability. Its partial derivative for vertex \(v\) is the
expected change in the drop when \(v\) is deleted, with other
coordinates sampled at probability \(p\). That change is either
zero or one. It is one exactly when \(v\) belongs to a minimum
transversal of the hypergraph before deleting \(v\). One direction
follows by removing \(v\) from that transversal. In the other
direction, adjoining \(v\) to a minimum transversal after deletion
gives a minimum one before deletion. Multiplying each partial
derivative by \(1-p\) counts the same event for surviving \(v\)
in \(H_D\). Summing by the chain rule proves the formula, including
the right derivative at zero. Bounding this expected union
throughout \(0\le p\le\delta\) by a constant times \(K\delta m\)
would suffice for (4) with a different absolute constant. The
modular proof supplies such a bound through \(U\); the interval
geometry would have to supply a replacement in general.

## Offline verification

Run from the repository root with Python 3.10 or later.

    python3 -B experiments/erdos530/upper-sidon-deletion/check.py

The checker verifies the arithmetic comparisons for the explicit
margin, tests the modular formula against exact deletion distributions,
and verifies the padded obstruction on a finite integer instance.
It reuses the accepted sum-collision and transversal enumerators.
The general estimates and the parameter transfer from §5 are proved
above. The repository check tests the Lean build and the axiom policy.
