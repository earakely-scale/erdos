# Maximum shift-2 coverage at four points in \(\mathbb Z_{48}\)

An admissible balanced four-point system covers at most **41 of the 48 residues**. One maximizer is
\[
 A=\{0,1,5,21\},\qquad X=\{1,9,32,43\},\qquad Y=\{24,34,43,46\}.
\]
It misses \(2,7,14,15,18,30,35\). The example previously recorded in §5 covers 37 residues.
The upper bound and classification below are finite exhaustive computations. The counting
identity used by the first enumeration has a paper proof. This is a calibration for the
three-type subsystem of the partition \(04|15|2|3|6|7\). Its asymptotic constant and the
integer partition problem remain open. [Three-type system, Lemma 1 and §5](NOTES.md)

## The two kinds of overlap

In an abelian group write \(D_S=\{s-t:s,t\in S,\ s\ne t\}\). The sets \(A,X,Y\) are
labelled and each has size \(k\). Admissibility means the following four conditions hold.

1. Each set is Sidon, including doubled summands, and \(D_A,D_X,D_Y\) are pairwise disjoint.
2. \((X-Y)\cap D_A=\varnothing\).
3. \(X+X\) avoids every sum of two distinct elements of \(A\).
4. \((X+Y)\cap(A+A)=\varnothing\).

**Proposition.** Put \(U=(X-A)\cup(A-X)\cup(Y-A)\). Every admissible triple satisfies
\[
 |U|=3k^2-k|X\cap Y|-\sum_{a\in A}\#\{(x,x')\in X^2:x+x'=2a\}.
 \tag{1}
\]

**Proof.** Condition 1 makes each of the three difference maps injective on its
\(k^2\) input pairs. For example, \(x-a=x'-a'\) would otherwise give a common
nonzero element of \(D_X,D_A\). It also gives \(|X\cap Y|\le1\), since two
shared points would give a common nonzero difference.

An equality \(x-a=y-a'\) forces \(a=a'\) and \(x=y\) by condition 2. This
intersection therefore contains exactly \(k|X\cap Y|\) residues. An equality
\(x-a=a'-x'\) forces \(a=a'\) by condition 3, so \(x+x'=2a\).
Conversely, every such ordered solution produces one residue in the intersection.
Injectivity in both lists makes the correspondence bijective. This includes
\(x=x'\) and works in groups of even order. Finally \(a-x=y-a'\) would give
\(x+y=a+a'\), which condition 4 excludes. The two counted intersections are
disjoint, and inclusion-exclusion gives (1). ∎

For the maximizer above, \(X\cap Y=\{43\}\) accounts for four repetitions.
The intersection \((X-A)\cap(A-X)=\{0,4,44\}\) accounts for the other three.

For each \(a\), the Sidon property allows at most one unordered \(X\)-pair
of sum \(2a\), hence at most two ordered pairs. Together with
\(|X\cap Y|\le1\), (1) gives \(|U|\ge 3k^2-3k\). Thus any sequence of
admissible balanced systems in \(\mathbb Z_{3k^2}\) with \(k\to\infty\)
would cover a proportion tending to one. Existence of such a sequence is open.
[Earlier coincidence bound, §2](NOTES.md#2-exact-conditions)

## Finite classification

**Theorem (exhaustive computation).** For \(N=3k^2\) and \(k=2,3,4\),
the following table lists **every** attained value of \(|U|\) in \(\mathbb Z_N\).
Counts distinguish ordered triples of sets and use the original labelled residues.

| \(k\) | \(N\) | Coverage (number of triples) | Total | Maximum |
|---:|---:|:---|---:|---:|
| 2 | 12 | 9 (3,072), 10 (1,344), 11 (864) | 5,280 | 11 |
| 3 | 27 | 21 (22,842), 22 (35,964), 23 (45,198), 24 (26,244) | 130,248 | 24 |
| 4 | 48 | 37 (1,536), 38 (1,536), 39 (3,072), 41 (3,072) | 9,216 | 41 |

The smaller maxima are attained by \((\{0,1\},\{0,3\},\{5,7\})\) in
\(\mathbb Z_{12}\) and \((\{0,1,4\},\{1,10,26\},\{8,15,20\})\) in
\(\mathbb Z_{27}\).

At \(k=4\) there are twelve orbits under simultaneous affine maps \(z\mapsto uz+t\)
with \(u\) a unit. Each has size \(48\varphi(48)=768\). Every orbit has
\(|X\cap Y|=1\), so requiring disjoint \(X,Y\) discards all 9,216 systems.
The program prints one full representative per orbit. Grouping by its first set gives
the following counts.

| \(A\) representative | Cover 37 | Cover 38 | Cover 39 | Cover 41 |
|:---|---:|---:|---:|---:|
| \(\{0,1,3,22\}\) | 2 | 0 | 2 | 0 |
| \(\{0,1,4,11\}\) | 0 | 2 | 0 | 0 |
| \(\{0,1,5,21\}\) | 0 | 0 | 0 | 2 |
| \(\{0,1,10,31\}\) | 0 | 0 | 0 | 2 |
| \(\{0,1,17,21\}\) | 0 | 0 | 2 | 0 |

## Exhaustiveness and reproduction

The first program enumerates all \(k\)-subsets with exactly \(\binom{k+1}{2}\)
distinct unordered sums. This gives 60, 2,592 and 119,040 Sidon sets at the three
sizes. Affine maps preserve the four conditions and the cardinality of \(U\).
The program partitions possible first sets into 4, 6 and 184 orbits. For each
representative \(A\) it scans **every** Sidon \(X\) passing conditions 1 and 3
for \(A,X\). A bit per candidate \(Y\) records whether its differences avoid
\(D_A\cup D_X\) and all its points avoid the forbidden differences and sums in
conditions 2 and 4 for every \(x\in X\). Those tests are exactly the remaining
conditions. The surviving bits split by whether \(X\cap Y\) is empty.
Equation (1) gives the coverage in each part. Multiplying its population by
the actual size of the orbit of \(A\) counts the labelled triples, including
when \(A\) has a nontrivial stabilizer. At \(k=4\) the program also expands
the triple orbits, counts their distinct images, and recovers the same table
from direct unions. [First enumeration](near_tiling.py)

The independent program uses distinct directed gaps to recognize Sidon sets.
A repeated directed nonzero gap is equivalent to a repeated unordered sum,
including a doubled summand. It takes one \(A\) per translation class. Each
class has size \(N\), because a nonzero translation preserving \(A\) would
occur as a directed gap \(k\) times. For each \(Y\) with \(D_Y\cap D_A=\varnothing\),
conditions 2 and 4 give the allowed individual residues for \(X\). At \(k=2,3\)
the program scans the Sidon catalogue for \(X\). At \(k=4\) it enumerates all
four-subsets of the allowed residues. It checks the internal differences and
sums of each candidate and forms all three difference sets explicitly. This
recomputes the entire first table without (1) or affine-unit reduction.
[Direct enumeration](near_tiling_direct.py)

From this directory, run the following with Python 3.10 or later.

~~~sh
python3 -ISB near_tiling.py
python3 -ISB near_tiling_direct.py
~~~

The first program also checks the old 37-residue example and runs the accepted
cyclic conditions and integer transversal predicate on the witnesses. Integer
representatives give admissible systems because every integer equality gives
the corresponding congruence. The upper bound counts systems satisfying all
four conditions modulo 48. The wider Erdős problem asks for the
largest Sidon subset guaranteed in every \(N\)-point set. Literature was
checked only against the offline collection. [Accepted witness predicates](check_examples.py) · [Phal and Gemini, introduction](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
