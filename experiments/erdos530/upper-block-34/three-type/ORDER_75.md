# Balanced three-type systems in the abelian groups of order 75

**Theorem (exhaustive computation).** In each abelian group of order 75, the largest \(k\) for which there is an admissible triple \((A,X,Y)\) with \(|A|=|X|=|Y|=k\) is **four**. Two independent searches find zero labelled triples at \(k=5\) in \(C_3\times C_5^2\). They also reproduce the accepted cyclic exclusion. Here are the counts, with the types \(A,X,Y\) distinguished and each individual set unordered. [Cyclic classification](ADMISSIBLE_555.md) · [Replay log](order75.log)

| Group | Sidon five-sets | Affine orbits of Sidon five-sets | Labelled \((A,X)\) reaching the \(Y\) search | Admissible \((A,X,Y)\) |
|---|---:|---:|---:|---:|
| \(C_{75}\) | 8,619,750 | 2,916 | 6,925,380,000 | 0 |
| \(C_3\times C_5^2\) | 8,542,800 | 3,667 | 7,162,380,000 | 0 |

An abelian group of order 75 is the product of its 3-primary and 5-primary components. The first is \(C_3\), and the second is either \(C_{25}\) or \(C_5^2\). In the first case \(C_3\times C_{25}\cong C_{75}\). The second gives the other row. This result concerns the finite-group three-type model. The integer block problem asks for admissible profiles at unbounded lengths. [Three-type model, §§0–3](NOTES.md)

## Equations counted

For a set \(S\), write \(D_S=\{s-t:s,t\in S,\ s\ne t\}\). A triple satisfies the four conditions of Lemma 1 when the following hold in the group. [Lemma 1](NOTES.md#2-exact-conditions)

1. All directed differences from unequal pairs within \(A,X,Y\) are distinct in the combined list.
2. \((X-Y)\cap D_A=\varnothing\).
3. \((X+X)\cap\{a+b:a,b\in A,\ a\ne b\}=\varnothing\).
4. \((X+Y)\cap(A+A)=\varnothing\).

The sumsets include doubled summands. Condition 3 permits a sum of \(X\) to equal \(2a\), subject to the other equations. A common point of \(X,Y\) contributes zero to \(X-Y\), which condition 2 permits. An internal Sidon check by unordered sums is equivalent to the directed-difference check. A nontrivial equality \(s+t=s'+t'\) can be ordered to give two distinct ordered representations of the nonzero difference \(s-s'=t'-t\), and conversely.

## Exhaustion and orbit weights

Both programs extend the accepted cyclic enumerators with componentwise group arithmetic. On a product of cyclic factors they use all maps \(z\mapsto uz+t\), with \(t\) any group element and \(u\) a unit in each coordinate. These maps preserve the four conditions because both sides of a sum equality acquire \(2t\), and directed differences are multiplied by the same invertible \(u\). For the noncyclic row there are \(75\cdot 2\cdot4\cdot4=2{,}400\) such maps. This subgroup suffices for orbit reduction. Any map taking the fixed set to another member of its orbit bijects the corresponding completions. Each representative therefore has weight equal to its number of **distinct** images, counting stabilizers correctly.

- The first program fixes \(A\). It visits every increasing Sidon five-tuple and marks the ranks of all affine images of each new representative. It builds \(X\) in increasing order, testing each new directed difference against those already used and each new sum, including \(2x\), against the off-diagonal sums of \(A\). For each \(x\) it intersects the eligible \(Y\)-sites with those satisfying conditions 2 and 4. If fewer than five sites survive, that branch has no completion. Otherwise it builds \(Y\) by the remaining internal difference tests. At a complete triple every equation has been tested. [A-first search](admissible_kkk.c)
- The second program fixes \(X\). It enumerates all five-sets, recognizes Sidon sets by their fifteen unordered sums, and takes the least combinatorial rank in each affine orbit. It obtains the orbit weight by sorting image ranks. It grows \(A\) using new internal sums, disjoint differences and condition 3, then computes the \(Y\)-sites directly from the completed \(A,X\). At every leaf it rechecks the original four conditions. Each pruning rule in either program is necessary for every completion of the partial sets. The independent Boolean witness flags stayed clear in both searches for both groups. [X-first search](admissible_kkk_x.c)

The A-first program uses coordinates in \(C_3\times C_5\times C_5\). The X-first program uses \(C_5\times C_{15}\). The map \((u,v)\mapsto(v\bmod3,u,v\bmod5)\) is an isomorphism. A separate Cartesian-tuple implementation verifies the bijection and all 5,625 additions. In each encoding it also checks every C addition, subtraction and coordinate-unit permutation. Both programs reproduce the accepted nonzero counts and complete coverage histograms for \(C_{12},C_{27},C_{48}\). Direct Python enumeration of all \(1{,}728{,}000\) labelled triples of two-sets in \(C_4^2\), without orbit reduction, reproduces 73,728 admissible triples and the same coverage histogram. [Positive cyclic controls](NEAR_TILING.md) · [Checker](check_order75.py)

## Four-point witnesses

| Group | \(A\) | \(X\) | \(Y\) | \(\lvert(X-A)\cup(A-X)\cup(Y-A)\rvert\) |
|---|---|---|---|---:|
| \(C_{75}\) | \(0,1,3,7\) | \(0,9,14,22\) | \(9,27,37,48\) | 41 |
| \(C_3\times C_5^2\) | \((0,0,0),(1,0,0),(0,1,0),(1,2,0)\) | \((0,0,0),(0,0,1),(2,2,1),(1,0,2)\) | \((0,0,1),(0,2,2),(1,3,3),(0,4,4)\) | 43 |

The tuple checker tests all four conditions on both witnesses. Each has \(A\cap X\ne\varnothing\) and \(X\cap Y\ne\varnothing\). The conditions persist under taking subsets in each type, so every balanced triple of size at least five would contain a balanced five-point triple. Thus every admissible triple in either group satisfies \(\min(|A|,|X|,|Y|)\le 4\), with equality attained. [Witness verification](check_order75.py)

## Reproduction and sources

Run these commands from this directory with Python 3 and a C compiler supporting `unsigned __int128`. The checker compiles both programs in a temporary directory.

~~~sh
python3 -ISB check_order75.py > /tmp/three-type-order75.log
diff -u order75.log /tmp/three-type-order75.log
~~~

For context on Erdős #530, Phal and Gemini give a strict upper bound below \(\sqrt N\). Bailleul and Riblet obtain the universal lower coefficient \(1/(3\sqrt3)\). The October sidon-palomar report is the earliest proof of \(2/(3\sqrt3)\) in the available offline collection, followed by Park's proof. Literature checking was limited to that collection. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
