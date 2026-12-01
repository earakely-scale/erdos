# Cyclic Sidon set extensions at small orders

For a prime power $q$, put $n=q^2+q+1$. A Sidon set in $\mathbb Z_n$
has distinct ordered differences between distinct points. A perfect
difference set has each nonzero residue as a difference exactly once.
At size $q+1$, the Sidon condition implies perfection because
$q(q+1)=n-1$. The finite cases below concern Conjecture 5.4, attributed
to Michael Tait in [Eberhard and Manners](https://arxiv.org/html/2107.05744#S5).

## Finite results

The table counts size-$q$ Sidon sets that contain both 0 and 1. A set
is extendible if one can adjoin a residue to make a perfect difference set.

| $q$ | $n$ | Anchored sets | Extendible | Affine orbits of Sidon sets |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 7 | 1 | 1 | 1 |
| 3 | 13 | 8 | 8 | 2 |
| 4 | 21 | 60 | 6 | 11 |
| 5 | 31 | 364 | 40 | 19 |
| 7 | 57 | 3464 | 72 | 130 |
| 8 | 73 | 4368 | 56 | 78 |
| 9 | 91 | 3252 | 96 | 65 |
| 11 | 133 | 360 | 360 | 4 |
| 13 | 183 | 480 | 480 | 6 |

For $q=2$, the only anchored set is $\{0,1\}$, and $\{0,1,3\}$ is
a perfect difference set modulo 7. The remaining rows are verified by
exhaustive computation.

**Finite theorem (exhaustive computation).** Every 11-element Sidon
set in $\mathbb Z_{133}$ and every 13-element Sidon set in
$\mathbb Z_{183}$ lies in a perfect difference set. In each modulus,
all the size-$q$ Sidon sets arise by deleting one point from an affine
image of the corresponding explicit Singer set in `verify.py`.
The census finds 360 and 480 anchored sets, respectively. The verifier
constructs that many distinct anchored deletions in the two moduli,
which exhaust the census. Every affine orbit has an anchored member by
the unit-difference argument below, so this proves the statements for
arbitrary sets. The $q=13$ log lists all six canonical representatives,
their weights and a completing point for each.

## Why the search is exhaustive

**Anchoring.** A size-$q$ Sidon set has $q(q-1)$ distinct nonzero
differences. For every $q$ tested, this exceeds the number
$n-1-\varphi(n)$ of nonzero nonunits. For the nine moduli
$7,13,21,31,57,73,91,133,183$, the latter counts are
$0,0,8,0,20,0,18,24,62$, respectively. Thus some ordered pair $a,b$
has $b-a$ a unit. The map $x\mapsto (x-a)/(b-a)$ sends those points
to $0,1$. All maps $x\mapsto ux+t$ with $u$ a unit are bijections
and multiply ordered differences by $u$. They preserve the Sidon
property and extendibility.

**Distance masks.** For $a<b$ in the standard representatives, the
distance $\min(b-a,n-(b-a))$ represents the pair of residues
$\{b-a,a-b\}$. Because $n$ is odd, the two residues of each pair
are distinct. Distinct unordered pairs therefore produce disjoint
ordered differences exactly when their distances are distinct.

An increasing prefix $P$ has a mask $U$ of its used distances.
The candidate list consists of the larger points $y$ for which
$P\cup\{y\}$ is Sidon. Its entry for $y$ stores the mask $E_y$
of the distances from $y$ to $P$. The initial list tests this
condition directly with $P=\{0,1\}$. Upon selecting $x$, the new
used mask is $U\cup E_x$. For each later candidate $y$, the
distances in $E_y$ are already distinct and disjoint from $U$.
It remains to test $E_x\cap E_y=\varnothing$ and to check that
the distance between $x$ and $y$ belongs to none of
$U,E_x,E_y$. This gives exactly the new candidate list, with that
last distance added to each retained $E_y$. Any point removed
for a collision stays invalid in every larger prefix. If too few
candidates remain, that prefix cannot reach size $q$.
The increasing order gives each anchored Sidon set a unique path.

**Affine pruning.** The canonical representative is the lexicographically
smallest increasing list in an affine orbit. As the orbit contains a set
with both 0 and 1, its minimum begins with that pair. For a prefix
that begins with 0 and 1, the only possible smaller images also start
with that pair. They are exactly the images from ordered unit-difference
pairs in the prefix, using the normalizing map in the anchoring argument.
The implementation checks the third point first. A transformed third
point below the current one certifies a smaller image, while a bigger
one certifies a bigger image. For a tie it compares the whole image by
the first bit at which the equal-cardinality point sets differ.

Every increasing prefix $P$ of a canonical full set $S$ must itself
be canonical. If some affine map $f$ made $f(P)$ lexicographically
smaller than $P$, the first $|P|$ points of $f(S)$ would be
lexicographically no larger than $f(P)$ since $f(P)\subseteq f(S)$.
They would then be smaller than $P$, contrary to minimality of $S$.
Thus canonical pruning keeps the path to each orbit minimum. At a
canonical leaf, all anchored images are obtained using the ordered
unit-difference pairs as above. The code deduplicates these images and
uses their number as the weight of the orbit. In anchored mode every
anchored leaf has weight one.

**Extension test.** For each leaf, the search tries every point outside
the set, including points smaller than the last mark, until it finds a
completion or exhausts the residues. A point works exactly when all its
distances to the leaf are distinct and unused. If a leaf is extendible,
so is its entire orbit.

## Offline reproduction

Run these commands from the repository root with GCC or Clang and Python 3.
The wider C++ mask uses the `unsigned __int128` extension.
The size-13 run in anchored mode took about seven minutes on the swarm host.

```sh
set -e
c++ -std=c++17 -O3 -Wall -Wextra experiments/tait/search.cpp -o /tmp/erdos-tait
for q in 3 4 5 7 8 9 11; do /tmp/erdos-tait anchored "$q"; done > /tmp/tait-anchored.log
for q in 3 4 5 7 8 9 11; do /tmp/erdos-tait canonical "$q"; done > /tmp/tait-canonical-small.log
/tmp/erdos-tait canonical 13 --list > /tmp/tait-canonical13.log
/tmp/erdos-tait anchored 13 > /tmp/tait-anchored13.log
diff -u experiments/tait/anchored.log /tmp/tait-anchored.log
diff -u experiments/tait/canonical-small.log /tmp/tait-canonical-small.log
diff -u experiments/tait/canonical13.log /tmp/tait-canonical13.log
diff -u experiments/tait/anchored13.log /tmp/tait-anchored13.log
python3 experiments/tait/verify.py > /tmp/tait-verify.log
diff -u experiments/tait/verify.log /tmp/tait-verify.log
```

The two search modes agree on the full anchored census, including at
$q=13$. The independent
Python verifier uses literal directed residues and plain combinations to
recompute the counts for $q=3,4,5,7$. It also tries every possible
extension of each logged counterexample. For $q=11,13$ it independently
checks an explicit perfect difference set and counts the distinct anchored
subsets obtained from all of its affine images by deleting one point.
For $q=13$ it checks every listed completion directly, expands the six
orbits independently by trying all affine maps, and compares the union
with the set of anchored Singer deletions.
