# Localized parallelogram counts for \(04|15|2|3|6|7\)

The exact maximum of the constant-profile relaxation stays at
\(\sqrt{57975781}/5000\) in units of \(\sqrt L\) when it keeps **both side
lengths and the location of every parallelogram**. This gives
\(0.5384040\ldots\sqrt M\) for \(M=8L\), above
\(\beta\sqrt M=3\sqrt M/(4\sqrt2)\). The certificates give the same four-point
counts when records are grouped by either difference or by their sum.
They thereby settle the localized linear test left open in the four-column
note. Realizing these counts by one family of fibres remains open.
[Earlier packing optimum, Proposition 3](../NOTES.md#4-certifying-the-global-optima) ·
[Integrated four-column test, §3](../four-column/NOTES.md#3-the-constant-profile-of-04152367)

## 1. What is tested

Write \(A,\ldots,F\) for the six types
\(\{0,4\},\{1,5\},\{2\},\{3\},\{6\},\{7\}\). A fibre of type \(P\) in column
\(x\in I_L=\{0,\ldots,L-1\}\) offers all sites \(x+bL\), \(b\in P\).
In an admissible family the fibres are disjoint and every transversal is an
integer Sidon set, including uniqueness of doubled summands. A constant
profile has \(\alpha_P\sqrt L\) fibres of type \(P\) to leading order,
uniform in the rescaled column. Thus for specified types \(P,Q\) the scaled
pair-counting measure converges to \(m_{PQ}\,dx\,dy\) on the unit square,
where \(m_{PQ}=\alpha_P\alpha_Q\). This follows by taking the product of
the two one-point measures. Removing diagonal pairs costs \(O(\sqrt L)\)
before division by \(L\).

For a difference residue \(1\le d<L\), a record specifies its ordered type
pair and its two columns. The two possible differences are \(d\) and \(d-L\).
Their physical differences, in units of \(L\) after subtracting \(d\), use
the shift sets \(P-Q\) and \(P-Q-1\), respectively. A packing has pairwise
disjoint shift sets. For a sum residue \(0\le u<L\), a record specifies an
unordered fibre pair. The two possible sums \(u+L\) and \(u\) use the shift
sets \(P+S+1\) and \(P+S\). At either kind of residue we allow a probability
distribution on packings, with column positions attached to each record.

For four distinct columns \(x,y,z,t\) with types \(P,Q,R,S\), put
\(j=(x-y-z+t)/L\) whenever this is an integer. Then \(j\in\{-1,0,1\}\).
There are three ways to count this specified quadruple.

| Grouping | First record | Second record |
|---|---|---|
| Difference | \(x-y\) of types \(P,Q\) | \(z-t\) of types \(R,S\) |
| Crossed difference | \(x-z\) of types \(P,R\) | \(y-t\) of types \(Q,S\) |
| Sum | \(x+t\) of types \(P,S\) | \(y+z\) of types \(Q,R\) |

The localized test equates the probabilities of the corresponding two-record
events in all three rows, at the specified columns. It also requires the
one-record intensities given by the profile and shift packing at each residue.
Thus one can test any position-dependent weight, including any four windows
and any specified two signed side lengths. A profile passing this test has
compatible *counts*. A construction for the original problem needs
a single choice of fibres inducing all the records at once.

Here is why these are necessary conditions in the asymptotic relaxation.
The three rows in an actual family count the same quadruple. There are at
most 14 ordered pairs of distinct fibres in the same column, by Lemma 2 of
the four-column note. Discarding one fibre of each such pair costs \(O(1)\)
fibres. At a given nonzero difference residue there are at most 72 records
by Lemma 2(1), one per ordered type pair and sign. A conflict between records
of four distinct fibres would give a repeated physical difference in a
transversal. A shared fibre in opposite positions gives a midpoint as in
Lemma 2(4), with \(O(n)\) such comparisons in total for \(n\) fibres and the
three values of \(j\). Identical first or identical second fibres now force
the same record. Reversal at \(d=L/2\) affects at most one residue. Removing
these exceptional residues and their reversals therefore costs \(O(n)\)
pair and four-point records. Removing the \(O(1)\) fibres above has the same
cost for four-point records, since each has \(O(n)\) partners and a bounded
number of completions per difference. For sums, two different unordered
pairs sharing a fibre cannot have the same residue after columns have been
made distinct. Disjoint pairs with overlapping shifts would repeat a
physical sum. This gives the sum packing directly. Finally \(n=O(\sqrt L)\)
by the distinct positive differences of any transversal. All these
errors vanish after division by \(L\).
[Finite identity and degeneracies, Theorems 1 and 3](../four-column/NOTES.md) ·
[Physical shift packing, Theorem 1](../NOTES.md#1-a-finite-window-inequality)

## 2. The attained maximum

**Theorem 1 (paper proof with exact finite certificates).** For each direction
\(v\) below, put \(D=\sum_P v_P^2\) and \(\alpha=v/\sqrt D\). For every odd
\(L\ge3\) there are marked difference and sum packing laws with the following
properties.

1. For specified distinct columns and types the one-record probability in
   either grouping is \(m_{PQ}/L\).
2. For each quadruple of four distinct columns in §1, all three groupings
   have the same probability \(C_j(P,Q,R,S)/L^2\). The rational
   \(C_j\) is independent of the columns and vanishes if
   \(-j\in P-Q-R+S\). Reversing differences gives the prescribed reversed law.
3. These profiles attain the following squared means per \(L\) in the
   eight-block host.

| \(v\), in type order \(A,\ldots,F\) | \((w^{\mathsf T}\alpha)^2\) |
|---|---:|
| \((1,1,1,1,1,1)\) | \(340808521/150000000\) |
| \((18,17,19,13,20,15)\) | \(6405281089/2762500000\) |
| \((3295,3016,3500,2350,3600,2700)\) | \(57975781/25000000\) |

Here \(100d_b=(55,62,30,53,62,64,28,46)_b\) are the deletion probabilities
and \(w_P=1-\prod_{b\in P}d_b\). The threshold squared in this table is \(9/4\).
The last direction attains the global maximum of the localized relaxation.
Indeed at signed difference \(d>0\) the shift zero can be occupied by at most
one of the records \(P,P\). Its expected load is
\((1-d/L)\sum_P\alpha_P^2\). Taking \(d=1\) and \(L\to\infty\) gives
\(\sum_P\alpha_P^2\le1\). Equivalently this is the accepted shift-zero
window bound. Cauchy–Schwarz gives \(w^{\mathsf T}\alpha\le\|w\|_2\) and the
last direction is exactly \(5000w\). The certificate below proves attainment.
[Block weights and earlier upper bound](../NOTES.md#4-certifying-the-global-optima)

### The two choices of interval

All shifts for a type pair lie in one residue class modulo four. In each
physical residue class \(c\) we sample one packing. The four samples are
independent. The following table fixes conventions for both constructions.
The first branch is denoted \(+\), the second \(-\). The symbol \(a\) is
the fraction of all possible first columns in the \(+\) branch and
\(b=1-a\).

| Records | \(+\) value and shift | \(-\) value and shift | \(a\) |
|---|---|---|---:|
| Ordered differences at \(d\) | \(d,\ P-Q\) | \(d-L,\ P-Q-1\) | \((L-d)/L\) |
| Unordered sums at \(u\) | \(u+L,\ P+S+1\) | \(u,\ P+S\) | \((L-1-u)/L\) |

For differences the required marginal of label \(e=(P,Q)\) before
multiplication by \(a\) or \(b\) is \(h_e=m_{PQ}\). For sums let
\(e=\{P,S\}\) denote a sorted *pair with repetition*, let
\(g_e=1+\mathbf1_{P=S}\), and put \(h_e=m_{PS}/g_e\). We will sample a first
column uniformly and then forget the order for two equal types. This gives
two orientations of a specified pair at distinct columns when \(P=S\).

### The probability distributions

For each of the two tables of labels, the certificate gives a law on
pure packings of the unshifted sets in each residue class. Each label has
marginal \(h_e\). At physical class \(c\), use the following three cases.

* With probability \(a^2\), draw a pure packing of \(+\) labels in the
  class that shifts to \(c\).
* With probability \(b^2\), do the same for \(-\) labels.
* With probability \(2ab\), draw a mixed packing with at most one label of
  each sign. Its within-law marginal is \(h_e/2\) for each eligible label.

The probabilities sum to one. The unconditional \(+\) marginal is
\(a^2 h_e+2ab\,h_e/2=a h_e\), and the \(-\) marginal is \(b h_e\).
For two distinct labels of the same sign in the same physical class, only
the pure branch contributes. Their joint mass is the square of the branch
width times their joint mass in the pure packing. Two records of the same
sign and label have joint mass zero when two different records are required.
For opposite signs in one class the joint mass is \(2ab\) times the relevant
mixed entry. Across classes the joint mass is the product of the marginals.

The mixed table stores one number \(X_{UV}\) for each ordered pair of sorted
type pairs \(U=\{P,S\}\), \(V=\{Q,R\}\). An entry can be positive only when
the residue classes of \(P+S+1\) and \(Q+R\) agree and the two sets are
disjoint. In the mixed **difference** packing the joint weight of the \(+\)
label \((P,Q)\) and \(-\) label \((R,S)\) in one class is \(X_{UV}\).
In the mixed **sum** packing the weight of \(+U,-V\) is
\(X_{UV}/(g_Ug_V)\). An unlisted entry has weight zero. Give each \(+\)
label its residual \(h_e/2\) minus its row sum as the weight of appearing
alone. Use column sums for the \(-\) labels, and put the remaining
probability on the empty packing. The checker verifies every residual
weight is nonnegative. The shared-class conditions in the two readings
are equivalent since both say \(P+S+1\equiv Q+R\pmod4\) on block residues.

### Attaching the columns

For every selected record, independently conditional on the packing, draw
the first column uniformly among those compatible with its signed
difference or sum. There are exactly \(aL\) or \(bL\) choices. A branch of
zero width has zero mass. For a sum, attach the first column to the first
type in sorted order. When the types agree, forget the order. For a
specified pair at distinct columns there are \(g_e\) first-column choices
giving that sum record. This proves the claimed one-record probability.

To see the four-point calculation, write
\(e=(P,Q)\), \(f=(R,S)\), \(U=\{P,S\}\) and \(V=\{Q,R\}\).
For the ordinary difference grouping divide the joint probability of
selecting the two labels by the two branch widths. Call the result \(C_j\).
For \(j=0\) this is their pure joint probability in a common class,
or \(m_e m_f\) across classes. Using two positive or two negative records
gives the same coefficient. For \(j=1\) it is \(2X_{UV}\) within a class and
\(m_e m_f\) across classes. Exchanging the two records gives \(j=-1\).
These definitions at positive widths also give the polynomial identities
at zero width without division.

The finite certificates verify, for all \(6^4\) type quadruples, that
the crossed difference gives exactly the same \(C_j\), and the sum label
coefficient is \(C_j/(g_Ug_V)\). For \(j=0\) this last identity constrains
the two pure tables jointly. For \(j=1\) it follows from the mixed table
within a class and from \(m_{PQ}m_{RS}=m_{PS}m_{QR}\) across classes.
Each of the two independent column choices divides the joint mass by
its width times \(L\). The sum grouping multiplies by \(g_Ug_V\) for
the number of orientations. This gives \(C_j/L^2\) in all three rows at
the specified columns. In particular the result holds before summing over
either side length. Multiplication by any bounded weight of
\((x,y,z,t)\) and summation preserves equality.

The pure difference law in class \(c\) is the reversal of that in
\(-c\bmod4\). The mixed law in \(c\) is taken to that in \(-c-1\bmod4\)
by exchanging the signs and reversing both labels. The checker verifies
these statements, including the singletons and the empty packing.
At \(L-d\) one may therefore use the reversed records from \(d\), with
their endpoints interchanged. Odd \(L\) avoids a self-paired nonzero
residue. This finishes the proof of Theorem 1.

The displayed probabilities concern four distinct columns. If a sampled
sum pair lands on its midpoint it can be omitted. One can also discard any
line on which two distinct sampled records share an endpoint. For each
choice of two labels there are \(O(L)\) placements with a shared endpoint
at one residue, each of probability \(O(L^{-2})\) by the same width
cancellation, including coincident endpoint choices. A single midpoint
has probability \(O(L^{-1})\) per sum label. Thus these discards, and the
reversals of discarded difference lines, cost \(O(1)\) expected lines over
all residues. There are boundedly many records per line. This repair
preserves the limiting equalities after division by \(L\). The leading
repeated-fibre terms of the actual four-column identity are the two trivial
pairings at \(j=0\). Their measures are
\(\mathbf1_{P=Q,R=S}\alpha_P\alpha_R\,dx\,dz\) on \((x,x,z,z)\) and
\(\mathbf1_{P=R,Q=S}\alpha_P\alpha_Q\,dx\,dy\) on \((x,y,x,y)\).
Crossing interchanges them. The other repeated-fibre terms are \(O(n)\)
before normalization, as in the finite identity of the four-column note.

## 3. Why the earlier certificates need different position laws

The accepted integrated witness picks its entire positive packing with
probability \(1-\theta\), where \(\theta=d/L\). Conditional on that branch
the packing distribution is independent of \(\theta\). The following
cut identity shows why attaching column positions to that choice cannot
give the required crossing, even if the positions are allowed to depend
on each other.

**Proposition 2 (paper proof).** Put \(K=(\sum_P\alpha_P)^2\). At a
positive rescaled difference \(0<\theta<1\), let \(R_\theta\) count the
records and \(H(\theta)=\mathbb E R_\theta^2\). Spatially uniform
one-record intensities and localized difference crossing for
nondegenerate records imply
\[
 \int_0^1(1-3\theta)H(\theta)\,d\theta\ \ge\ K(K-4)/12.                 \tag{1}
\]
Here shared-endpoint exceptions are taken with zero limiting mass, as
for actual families. Consequently the entire-packing choice just
described fails for every profile reaching the required mean.

**Proof.** Write \(W=1-\theta\) and mark the lower endpoints \(s_i\in[0,W]\)
of the positive records. For two distinct starts, put the larger first.
The ordered quadruple then has positive differences
\(\theta\) and \(|s_i-s_k|\) in the two groupings. Exchanging the middle
two columns exchanges these lengths bijectively. Summing over types and
both orders of the starts gives
\[
 \int_0^1\theta\,\mathbb E[R_\theta(R_\theta-1)]\,d\theta
 =\int_0^1\mathbb E\sum_{i,k}|s_i-s_k|\,d\theta .
\]
For a finite set of columns this is the same count with a sum over
positive integer differences. A three-term progression with equal side
lengths contributes the same weight on both sides.

Let \(B(t)\) count starts below \(t\). Exactly
\(2B(t)(R_\theta-B(t))\) ordered pairs of starts are separated by the cut
at \(t\). Integration gives
\[
 2\sum_{i,k}|s_i-s_k|
    =W R_\theta^2-\int_0^W (2B(t)-R_\theta)^2\,dt .
\]
The one-record intensities give \(\mathbb EB(t)=Kt\) and
\(\mathbb E R_\theta=KW\). The expected square is at least
\(K^2(2t-W)^2\). Substituting in the crossing identity, using
\(\int_0^W(2t-W)^2dt=W^3/3\),
\(\int_0^1 W^3d\theta=1/4\) and \(\int_0^1\theta W\,d\theta=1/6\),
gives (1).

In the earlier choice \(H(\theta)=(1-\theta)\mathbb E_\mu |I|^2\), with
\(\mu\) the fixed packing distribution, and
\(\int_0^1(1-3\theta)(1-\theta)d\theta=0\). Meanwhile
\(w^{\mathsf T}\alpha\ge3/2\) and \(\max_P w_P=18/25\) imply
\(K\ge625/144>4\). This contradicts (1). In the new law the expected
number of ordered pairs of distinct positive records is proportional
to \((1-\theta)^2\), as required by its position construction.
[Earlier two packing laws](../four-column/NOTES.md#3-the-constant-profile-of-04152367)

## 4. Certificate and scope

Each table row lists an integer mass and the labels in a packing. Divide by
the common denominator for that profile. The four lists run in residue
order \(0,1,2,3\). For example, the balanced profile's pure difference
row with labels \(CE,DD\) has moves \(\{-4\},\{0\}\) and mass
\(1612/19344=1/12\). In its mixed table the entry \(AA/EF\) has mass
\(624/19344=1/31\). It gives that same joint weight to \(+AE,-FA\)
in the difference table, and \(1/62\) to \(+AA,-EF\) in the sum table.
Take \(L=7\), \((x,y,z,t)=(5,1,3,6)\) with types \((A,E,F,A)\).
The difference pairs are \((4,-3)\) and, after crossing, \((2,-5)\).
The sum pair is \((11,4)\). Its branch widths are \(2/7,5/7\).
Of the two possible first columns for \(AA\) both give \(\{5,6\}\), and
one of five choices for \(EF\) gives the required positions. The sum
event thus has probability \(2(2/7)(5/7)(1/62)(2/2)(1/5)=2/1519\),
the same \(2X_{AA,EF}/7^2\) as in each difference grouping.
[Exact integer certificates](certificate.json)

The tables were found by linear programming. One can form the pure system
by listing every subset of the labels in one residue class with disjoint
shifts. Set the row marginals to \(h_e\), impose difference reversal,
and equate the difference and sum joint coefficients for every quadruple.
For the mixed system the unknowns are the 36 allowed \(X_{UV}\). Impose
nonnegativity of the joint, singleton and empty entries in both readings.
The proof uses the stored rational solutions. Its verifier uses only the
Python standard library and imports the accepted type and shift data.
[Exact verifier](check.py) · [Accepted type and shift data](../four-column/profile_certificate.py)

From the repository root run

~~~sh
python3 -IB experiments/erdos530/upper-block-34/last-case/check.py
scripts/check.sh
~~~

The verifier enumerates every packing in the certificates and computes
the two-record moments. It checks the three polynomial coefficients by
evaluation at \(a=0,1/2,1\), all four sign combinations, all \(1,296\)
type quadruples, physical conflicts and the crossing symmetries. On the
seven-column grid it independently enumerates which coordinates each
mark can select and checks all three groupings on 32, 104 and 32 ordered
quadruples of distinct columns at \(j=-1,0,1\), respectively.
It also checks the finite cut identity on all 510 subsets of intervals
of lengths one through eight.

The results here are paper proofs and exact rational computations. The
spatial tests leave open whether a common set of fibres can induce the
records on different lines. In particular, a host obstruction via the
transversal criterion still requires an actual family above threshold
for infinitely many \(M\). The literature comparison was limited to the
offline references. Phal and Gemini's sliding-window lemma supplies the
classical pair-counting background for the shift-zero bound.
[Transversal criterion, Proposition 1](../../upper-fibre-pairs/NOTES.md) ·
[Phal and Gemini, sliding-window lemma](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
