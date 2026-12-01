# Modular Golomb rulers of order 16

The construction search found explicit witnesses for 42 of the task's 97
moduli. The two positive cases outside Davydov et al.'s published
order-16 table are **312 and 314**.

| Modulus | A 16-mark ruler |
| --- | --- |
| 312 | 0, 4, 10, 11, 39, 128, 144, 159, 191, 210, 212, 215, 224, 237, 274, 282 |
| 314 | 0, 1, 14, 25, 29, 64, 74, 76, 81, 183, 191, 214, 217, 223, 244, 260 |

Each row is a finite arithmetic certificate. For each listed modulus $v$
the verifier computes every residue $a-b\bmod v$ with $a\ne b$. It
checks that the set of these residues has size $16\cdot15=240$ and excludes
zero. There are exactly 240 ordered pairs, so each difference is unique.
This independently checks every witness emitted by the C++ search, which
works with unordered circular distances. The verifier also checks all
136 unordered sums, including doubles.

The verifier lists the 44 moduli for which these construction passes
returned no witness.

## Published cases in the task range

Davydov, Faina, Giulietti, Marcugini and Pambianco give order-16 cyclic
configurations at $288,307,313,317,318$ and every $320\le v\le354$.
The search produced explicit witnesses for all 40. Buratti and Stinson
identify cyclic symmetric configurations with modular Golomb rulers.
[Davydov et al., Table 6.1](https://arxiv.org/pdf/1312.3837#page=23)
[Buratti and Stinson, Theorem 1.6](https://arxiv.org/pdf/2007.01908#page=2)

Gordon's Section III gives
$\operatorname{MGR}(15)=\{255\}\cup\{v:v\ge267\}$. A subset of 15 marks
in any 16-mark ruler preserves the uniqueness of directed differences.
Therefore none of $256,\ldots,266$ belongs to $\operatorname{MGR}(16)$.
This deduction uses Gordon's published exhaustive classification.
[Modular Golomb Rulers and Almost Difference Sets, Section III](https://arxiv.org/html/2408.16721v3#S3)

## Construction search

For each circular seed modulo $p$, the first pass multiplies the marks by
every unit modulo $p$, then translates each possible initial mark to 0
before taking the representatives in $[0,p)$. Multiplication by a unit
permutes directed differences and translation preserves them. These are
all source affine images that have some mark at 0. The pass also uses
ordinary rulers as integer seeds. It reduces each candidate modulo the
target $v$ and tests 16-mark subsets.

For two different residues let $d$ be their ordinary positive separation.
Their two directed differences are $d$ and $v-d$. Accordingly an
unordered pair contributes the key $\min(d,v-d)$. Equal keys from
different pairs give a collision. A key $v/2$ also gives a collision
because the two directions agree. The C++ subset search branches by
removing one endpoint of a conflicting pair, or one of the endpoints of
two pairs with the same key. A valid subset must omit at least one of
these endpoints, so this pruning preserves every valid subset of the
current candidate.

The repair pass starts from the witnesses from the first pass. After
recutting and reduction, it allows removals down to 14 retained marks.
When it reaches a collision-free subset, it enumerates additions by
increasing target residue, using the same collision test. The 312 witness
comes from repairing the witness at 323.

The final pass edits one internal gap of a cut by shifting its suffix.
For source periods within 35 of the target and seeds of at most 19
marks, it tries signed shifts between zero and the total period change,
excluding the endpoints and preserving a positive internal gap. It
reduces the edited marks modulo the target and runs the same subset test.
The 314 witness comes from a Bose seed at 288.

The ordinary seeds come from Table 2.2 of Dimitromanolakis's thesis. The
remaining seeds use Singer, Bose and Ruzsa constructions, including binary
finite fields for $q=16$. The seed generator checks the differences of
every seed before passing it to the search.
[Analysis of the Golomb Ruler and the Sidon Set Problems, Table 2.2](https://www.cs.toronto.edu/~apostol/golomb/main.pdf#page=26)

## Reproduce offline

Run from the repository root with Python 3, NumPy for the existing
finite-field module and a C++20 compiler.

```sh
experiments/mgr16/run.sh > /tmp/mgr16-results.log
diff -u experiments/mgr16/results.log /tmp/mgr16-results.log
python3 experiments/mgr16/verify.py /tmp/mgr16-results.log
scripts/check.sh
```

All witness certificates were checked by computation. The argument from
the published order-15 classification and the search-pruning arguments are
ordinary mathematical proofs.

## Exhaustive search for a restricted prefix range

The exhaustive program explores sorted representatives of affine orbits.
No canonical third mark lies in the inclusive ranges in
`prefix-results.log`. Thus the third mark must be below 8 for
267, 268, 269 and 271, and below 12 for 270. The smaller third marks
remain unresolved. At 270 the search through third mark 24 finished
before the time limit interrupted the next branch. The restarted
search begins at 25 and covers the rest of the range.

The counting bound is $k(k-1)\le v-1$ from the distinct nonzero residues.
For the tested order and moduli $k(k-1)$ also exceeds the number of
nonzero nonunits, which the program checks. At least one directed
difference $b-a$ is therefore a unit. The affine map
$x\mapsto(b-a)^{-1}(x-a)$ sends that pair to $0,1$. It follows that the
lexicographically least sorted list under affine maps starts with $0,1$.
Any sorted prefix of that list is also lexicographically least under
affine maps. If an image of the prefix were lexicographically earlier,
the corresponding image of the whole list would have its earliest entries
at most the sorted image of the prefix and would also be earlier.

Any affine image of a prefix which can improve it must map two existing
marks to $0,1$. The program checks triples for images whose third mark
could be smaller than the current third mark. It checks only triples
involving the newest mark because every earlier triple was already tested.
When that threshold is 3, a smaller possible third mark would be 2,
which repeats the difference from 0 to 1. For ties in the third mark
$t$, the program considers the map defined by each ordered pair $a,b$
of unit difference if $a+t(b-a)$ is also present. It compares the sorted
image to the current prefix.

The candidate pool holds the possible future marks in increasing order
and the circular distances from each to the prefix. Two prospective
marks are compatible only if their incident distances to the prefix are
disjoint and their mutual distance is unused, distinct from their
incident distances, and non-antipodal. These conditions give the updated
candidate pool after appending a mark. An extension must form a clique in
the pairwise compatibility graph, so a proper coloring with fewer colors
than the remaining number of marks rules it out. The program attempts a
greedy coloring when the pool is small.

If marks still need to follow a newly appended $x$, all subsequent gaps
from $x$ around to $0$ have distinct, currently unused circular
distance keys. The sum of their positive lengths is $v-x$, so the sum
of the smallest available keys for that many gaps is a lower bound for
$v-x$. This gives the gap pruning rule.

The independent small-modulus check agreed with brute force on 132
combinations of modulus, order and third-mark range. To reproduce a
logged exhaustion, pass its modulus, order 16 and the two inclusive
endpoints to the C++ program. A completed exhaustion exits with status 1 and
prints the visited node count on standard output. Branch progress is
written to standard error.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror experiments/mgr16/exhaust.cpp -o /tmp/mgr16-exhaust
python3 experiments/mgr16/check_exact.py /tmp/mgr16-exhaust
/tmp/mgr16-exhaust 267 16 8
```
