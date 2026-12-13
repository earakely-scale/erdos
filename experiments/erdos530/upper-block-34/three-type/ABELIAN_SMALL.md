# Balanced three-type systems in abelian groups of orders 12, 27 and 48

Of the seven noncyclic groups at these orders, exactly two admit a balanced
system. In \(C_2\times C_6\) all 576 labelled triples cover 9 elements.
In \(C_3\times C_9\) there are 103,518 triples and the maximum coverage is
24. At order 48 only the cyclic group admits a system. This classifies the
finite abelian models for \(k=2,3,4\) in the three-type subsystem of Erdős
problem #530. [Three-type model, Lemma 1](NOTES.md#2-exact-conditions)

## Counts and maximizers

Write \(C_d=\mathbb Z/d\mathbb Z\). The sets \(A,X,Y\subseteq G\) have
size \(k\), and \(D_S=(S-S)\setminus\{0\}\). A triple is counted when it
satisfies all four conditions of Lemma 1 in \(G\).

1. Each set is Sidon, with doubled summands included, and
   \(D_A,D_X,D_Y\) are pairwise disjoint.
2. \(X-Y\) avoids \(D_A\).
3. \(X+X\) avoids \(A\mathbin{\hat+}A=\{a+a':a,a'\in A,\ a\ne a'\}\).
4. \(X+Y\) avoids \(A+A\).

**Theorem (exhaustive computation).** The table gives the distribution of
\(c=|(X-A)\cup(A-X)\cup(Y-A)|\). Counts distinguish the three set labels
and all points of the group. A dash denotes an empty family.
The cyclic rows reproduce the earlier classification. [Cyclic counts](NEAR_TILING.md) · [Full output and witness coordinates](abelian_small.log)

| \(k\) | Invariant factors of \(G\) | Labelled triples | Maximum \(c\) | \(c\) (number of triples) |
|---:|:---|---:|---:|:---|
| 2 | 12 | 5,280 | 11 | 9 (3,072), 10 (1,344), 11 (864) |
| 2 | 2, 6 | 576 | 9 | 9 (576) |
| 3 | 27 | 130,248 | 24 | 21 (22,842), 22 (35,964), 23 (45,198), 24 (26,244) |
| 3 | 3, 9 | 103,518 | 24 | 21 (17,496), 22 (30,618), 23 (34,992), 24 (20,412) |
| 3 | 3, 3, 3 | 0 | — | — |
| 4 | 48 | 9,216 | 41 | 37 (1,536), 38 (1,536), 39 (3,072), 41 (3,072) |
| 4 | 2, 24 | 0 | — | — |
| 4 | 4, 12 | 0 | — | — |
| 4 | 2, 2, 12 | 0 | — | — |
| 4 | 2, 2, 2, 6 | 0 | — | — |

The classification of finite abelian groups gives this list. For orders
12 and 48, partition the exponents 2 and 4 of the 2-primary part and
combine its largest cyclic factor with \(C_3\). For order 27, the three
partitions of 3 give the three rows. The checker independently enumerates
all divisibility chains of invariant factors with each prescribed product.

At order 48 one can also see the effect of condition (iii). With only (i),
(ii) and (iv), the counts are 36,864 in \(C_2\times C_{24}\) and 73,728 in
\(C_4\times C_{12}\). Condition (iii) eliminates every one of these triples.
The other two noncyclic groups already have count zero before this test.

Maximizers in the two noncyclic groups are given in product coordinates.

| \(G\) | \(A\) | \(X\) | \(Y\) |
|:---|:---|:---|:---|
| \(C_2\times C_6\) | \(\{(0,0),(0,1)\}\) | \(\{(0,0),(1,2)\}\) | \(\{(0,3),(1,2)\}\) |
| \(C_3\times C_9\) | \(\{(0,0),(0,1),(1,0)\}\) | \(\{(0,2),(0,4),(2,6)\}\) | \(\{(1,0),(2,1),(2,6)\}\) |

Both have \(|X\cap Y|=1\). By the overlap identity, this costs \(k\) shifts.
The first witness loses one further shift to \(0+0=2\cdot0\) with \(0\in A\cap X\).
The second has no solution of \(x+x'=2a\), and \(A,Y\) share \((1,0)\).
Thus their coverages are \(12-2-1=9\) and \(27-3=24\). [Overlap identity](NEAR_TILING.md#the-two-kinds-of-overlap)

## Two exclusions on paper

**Proposition.** In \(\mathbb F_3^3\) even conditions (i), (ii) and (iv)
exclude a balanced three-point system.

**Proof.** Translate the triple so that \(A=\{0,u,v\}\). Since \(A\)
is Sidon, \(u,v\) are linearly independent. Set
\(H=\langle u,v\rangle\), \(s=u+v\), and \(L=\langle s\rangle\).
Then \(D_A=\{\pm u,\pm v,\pm(u-v)\}=H\setminus L\).
The doubles in \(A+A\) form \(-A\) and the off-diagonal sums form \(s-A\).
The set \(-A\) meets each of the three \(L\)-cosets in \(H\) once because
its nonzero differences avoid \(L\). Hence
\(H\setminus(A+A)=2s-A\) also meets each such coset once.

Suppose two elements of \(X\) lie in one \(H\)-coset \(d\). By (i) their
difference belongs to \(L\setminus\{0\}\), so \(D_X\) contains both nonzero
elements of \(L\). Another pair from \(Y\) in any one \(H\)-coset would
have a difference in \(D_A\) or \(D_X\). Thus \(Y\) meets each of the three
\(H\)-cosets once. Add its point in \(-d\) to the two points of \(X\).
The resulting sums are distinct elements of a single \(L\)-coset in \(H\).
Condition (iv) puts both in \(H\setminus(A+A)\), a contradiction. The
same argument interchanges \(X,Y\), as it uses only (i) and (iv).

Both sets must therefore meet each \(H\)-coset once. Choose a nonzero
\(d\in G/H\), with points \(x_i,y_i\) above \(i=d,-d\).
By (ii), \(\delta_i=y_i-x_i\) lies in \(L\). Equality
\(\delta_d=\delta_{-d}\) would give the common nonzero internal difference
\(x_d-x_{-d}=y_d-y_{-d}\), violating (i). Thus \(x_d+y_{-d}\) and
\(x_{-d}+y_d\) differ by a nonzero element of \(L\). They again lie in
one \(L\)-coset in \(H\), contradicting (iv). \(\square\)

**Proposition.** In \(C_2^3\times C_6\) there is no Sidon four-set.
Indeed, the doubles of a Sidon set are distinct, and \(2G\) has just
three elements. This explains the empty Sidon catalogue in the last row.

## Why the searches exhaust the labelled triples

The first program takes every \(k\)-subset whose \(\binom{k+1}{2}\)
unordered sums are distinct. It groups possible \(A\)'s under
\(p\mapsto up+t\), for \(t\in G\) and \(u\) a unit modulo the exponent of
\(G\). These maps multiply differences by \(u\) and send sums \(s\) to
\(us+2t\), preserving (i)–(iv) and coverage. For one \(A\) per orbit
it scans every Sidon \(X\) with \(D_X\cap D_A=\varnothing\) and
\((X+X)\cap(A\mathbin{\hat+}A)=\varnothing\). A point \(y\) is eligible
precisely when each \(x\in X\) has \(x-y\notin D_A\) and \(x+y\notin A+A\).
The program takes every eligible \(k\)-subset \(Y\) in the Sidon catalogue
with \(D_Y\cap(D_A\cup D_X)=\varnothing\) and forms the union of shifts.
Each distinct image of \(A\) has the same distribution of completions,
so multiplying by the number of distinct images counts all labelled triples,
including stabilizers of \(A\). [First enumeration](abelian_small.py)

The second program encodes group elements in the opposite coordinate order
and recognizes Sidon sets by their \(k(k-1)\) distinct directed differences.
It fixes \(Y\) up to translation alone. A nonzero translation preserving
\(Y\) would occur \(k\) times as an internal difference, so each orbit has
\(|G|\) members. Its least translate containing zero can be found by
subtracting each \(y\in Y\). For this representative it takes all Sidon
\(A\)'s whose gaps avoid \(D_Y\), retaining all sets with the same gaps
and sums. Now \(X\) must lie outside \((Y+D_A)\cup((A+A)-Y)\) by (ii)
and (iv). It tests every \(k\)-subset there for (i) and (iii).
For each survivor it evaluates the overlap identity and checks the shift
union directly. [Independent enumeration](check_abelian_small.py)

The second program also checks each surviving representative against the
original transversal definition in \(\mathbb Z\times G\). Each \(a\)
gets height 0 or 4, and \(X,Y\) get heights 2 and 6. It tests all
\(2^k\) choices by forming every unordered pair sum, including doubles.
The proof of Lemma 1 applies in this product since equal records have
equal integer height differences and equal group differences. At order 12
the program runs this test on **all** \(\binom{12}{2}^3=287{,}496\)
ordered triples in each group, before any symmetry or Sidon filter. For
each reported maximizer it also runs the accepted finite-group predicate.
[Lemma 1](NOTES.md#2-exact-conditions) · [Accepted group check](small_spectrum.py)

## Reproduction and scope

Run from this directory with Python 3.10 or later and the standard library.

~~~sh
python3 -ISB abelian_small.py > /tmp/abelian-small-replay.log
diff -u abelian_small.log /tmp/abelian-small-replay.log
python3 -ISB check_abelian_small.py /tmp/abelian-small-replay.log
~~~

The recorded runs took 18 seconds for the first enumeration and 3 minutes
34 seconds for the independent check. The latter also compares all three
cyclic histograms with the accepted log. [Cyclic enumerators and commands](ADMISSIBLE_555.md#reproduction)

The counts are finite computational results. The two propositions above
have paper proofs. The interval version of the three-type problem, its
asymptotic constant, and the full 34-partition question are open. [Finite group and interval models](NOTES.md#3-what-saturation-forces-in-the-cyclic-model)

For the surrounding Erdős problem, Phal and Gemini give an upper bound
below \(\sqrt n\). Bailleul and Riblet prove a lower bound by compression.
The earliest proof of the lower coefficient \(2/(3\sqrt3)\) in the
available literature is the October 2026 sidon-palomar report, followed
by Park's proof. Literature coverage is limited to the supplied offline
sources. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
