# No admissible \((5,5,5)\) system modulo 75

Task t-e264bde10d. Section 5 of [NOTES.md](NOTES.md) left \((5,5,5)\) undecided at
\(N=67,71,75,79\), because the 300 s cadical runs timed out. Two independent exhaustive enumerations
settle it.

**Theorem (exhaustive computation).** No subsets \(A,X,Y\subseteq\mathbb Z_{75}\) with
\(|A|=|X|=|Y|=5\) satisfy conditions (i)–(iv) of Lemma 1 modulo 75. The coincidences Lemma 1
permits are not excluded: a common point of \(X\) and \(Y\), a common point of \(A\) and \(X\) or of
\(A\) and \(Y\), solutions of \(x+x'=2a\), and doubled summands. The search imposes (i)–(iv) and
nothing else. The same holds modulo 67, 71, 79 and 80, by the first program only.

So balanced systems in \(\mathbb Z_{3k^2}\) exist for \(k=2,3,4\) (§5) and **not for \(k=5\)**.

**Scope.** This is the cyclic model of §3 only. An integer system with \(L=75\) need not satisfy
(i)–(iv) modulo 75 (§3, caveat; the regression case of `check_examples.py`), so nothing here
excludes admissible integer \((5,5,5)\) systems with \(L=75\). It also says nothing about the
asymptotic three-type constant, which stays open. No Lean is involved, and no literature was used.

## The conditions searched

In \(\mathbb Z_N\) write \(D_S\) for the nonzero directed differences of \(S\). The two programs
impose exactly the accepted predicate `cyclic_conditions` of `check_examples.py`:

- (i) the \(3k(k-1)\) directed differences of \(A\), \(X\), \(Y\) are distinct and nonzero. This
  says that each set is Sidon, doubled summands included, and that \(D_A,D_X,D_Y\) are pairwise
  disjoint;
- (ii) \(x-y\notin D_A\);
- (iii) \(x+x'\ne a+a'\) for \(a\ne a'\), the case \(x=x'\) included;
- (iv) \(x+y\notin A+A\), the case \(a=a'\) included.

Distinct directed differences imply distinct unordered sums: \(s+t=s'+t'\) with
\(\{s,t\}\ne\{s',t'\}\) gives the two different records \((s,s')\), \((t',t)\) with one value. So the
explicit sum test in `cyclic_conditions` is implied by (i).

## Symmetry reduction

For a unit \(u\) of \(\mathbb Z_N\) and any \(t\), the map \(g(z)=uz+t\), applied to all three sets,
preserves (i)–(iv). Directed differences are multiplied by \(u\), which is a bijection fixing 0, so
(i) and (ii) are preserved (\(D_{gA}=uD_A\)). In (iii) and (iv) both sides of each equation gain
\(2t\) and are multiplied by \(u\), and \(a\ne a'\) is preserved. Let \(T(A)\) be the set of pairs
\((X,Y)\) making \((A,X,Y)\) admissible. Then \(g\) maps \(T(A)\) bijectively onto \(T(gA)\), so
\[
 \#\{\text{labelled admissible triples}\}=\sum_{\text{orbits }O}|O|\cdot|T(A_O)|
\]
for any choice of representatives \(A_O\). Here \(|O|\) is the number of distinct images, so
nontrivial stabilizers are counted correctly. A set \(A\) that is not Sidon has \(T(A)=\varnothing\)
by (i), so only orbits of Sidon \(k\)-sets contribute. No other symmetry is used. In particular
\(X\) and \(Y\) are not interchangeable, because (iii) involves \(X\) only.

## The two programs

**First program, [admissible_kkk.c](admissible_kkk.c).** It visits the Sidon \(k\)-sets \(A\) in
lexicographic order. A bitmap over the \(\binom Nk\) ranks marks every image of each representative,
so the first set met in each orbit is its representative and its weight is the number of newly
marked images. For each representative it runs a depth-first search over increasing tuples
\(x_1<\dots<x_k\). Adding \(x\) requires that \(2x\) and every \(x+x_i\) avoid the off-diagonal sums of
\(A\) (iii). The new gaps \(\pm(x-x_i)\) must differ from each other and from \(D_A\) and the gaps
already in \(D_X\) (i). The residues still allowed for \(Y\) are those \(y\) with \(x-y\notin D_A\) and
\(x+y\notin A+A\) for every chosen \(x\) ((ii), (iv)). The branch stops when fewer than \(k\) remain.
\(Y\) is then chosen from the allowed residues by the same search, with gaps new and outside
\(D_A\cup D_X\) (i).

Each test is one of (i)–(iv) applied to elements already chosen, so no admissible triple is
pruned. At a leaf, every equation of (i)–(iv) has been tested, so every leaf is admissible. The
program records the coverage \(|(X-A)\cup(A-X)\cup(Y-A)|\) and \(|X\cap Y|\) of each leaf, weighted by
the orbit size. Residue sets are 128-bit masks, so \(N\le128\).

**Second program, [admissible_kkk_x.c](admissible_kkk_x.c).** It was written separately and differs
in each step.

- The orbit reduction is applied to \(X\). \(X\) runs over the \(k\)-sets with \(k(k+1)/2\) distinct
  sums whose rank is the least among all \(N\varphi(N)\) images. Its weight is the number of
  distinct images, found by sorting their ranks. No bitmap is used.
- \(A\) is built by depth-first search. Its sums must be new (Sidon by sums), its off-diagonal sums
  must avoid \(X+X\) (iii), and its gaps must avoid \(D_X\) and repeat nothing (i).
- \(Y\) is built from the residues allowed by (ii) and (iv), with gaps avoiding \(D_A\cup D_X\) and
  repeating nothing.
- Every complete triple is rechecked from scratch by `full()`, a transcription of
  `cyclic_conditions`, and counted only if it passes.

It uses plain integer arrays, not bit masks. So the two programs share no code and no
representation of residue sets.

## Validation on the accepted cases

Both programs reproduce the accepted exhaustive classification of [NEAR_TILING.md](NEAR_TILING.md)
(t-3a5fe9d6b7) completely: the number of Sidon sets, the number of affine orbits, the labelled
total and the full coverage distribution.

| \(k\) | \(N\) | Sidon sets | orbits | labelled triples | coverage distribution | accepted |
|---:|---:|---:|---:|---:|:---|:---:|
| 2 | 12 | 60 | 4 | 5,280 | 9: 3,072, 10: 1,344, 11: 864 | same |
| 3 | 27 | 2,592 | 6 | 130,248 | 21: 22,842, 22: 35,964, 23: 45,198, 24: 26,244 | same |
| 4 | 48 | 119,040 | 184 | 9,216 | 37: 1,536, 38: 1,536, 39: 3,072, 41: 3,072 | same |

The first program also finds \(|X\cap Y|=1\) for all 9,216 triples at \(k=4\), as NEAR_TILING.md
states. In the second program `full()` rejected none of the 368, 304 and 18 complete triples of
the three cases, so its pruning removed exactly the inadmissible triples there.

## Results at \(k=5\)

| \(N\) | Sidon 5-sets | orbits of \(A\) | labelled \((A,X)\) pairs reaching \(Y\) | labelled admissible triples | first program | second program |
|---:|---:|---:|---:|---:|---:|---:|
| 67 | 4,333,560 | 980 | 82,956,720 | **0** | 7 s | — |
| 71 | 6,163,794 | 1,241 | 846,355,216 | **0** | 18 s | — |
| 75 | 8,619,750 | 2,916 | 6,925,380,000 | **0** | 28 s alone, 59 s concurrent | 173 s, 0 triples (2,916 orbits of \(X\)) |
| 79 | 11,652,342 | 1,891 | 42,015,584,676 | **0** | 74 s | — |
| 80 | 10,903,040 | 4,380 | 44,205,514,240 | **0** | 220 s (during a Lean build) | — |

The times were measured on the shared 4-core machine while other jobs ran. The column of
\((A,X)\) pairs counts labelled pairs that satisfy (i) and (iii) and leave at least five residues
for \(Y\). It shows that the search space is not empty before the last stage. At \(N=75\) the two
programs agree on the number of Sidon 5-sets (8,619,750, by gaps and by sums) and on the number of
orbits (2,916).

## Cross-check above 64 residues

The first program stores residue sets as 128-bit masks, and the accepted cases (\(N\le48\)) use
only the low 64 bits. No \(k=5\) system was found up to \(N=80\), so there is no positive control
at \(k=5\). Instead both programs were run at \(k=4\) and \(N>64\), where the counts are large and
nonzero ([high_residue_k4.log](high_residue_k4.log)):

| \(N\) | \(k\) | Sidon sets | orbits | labelled admissible triples, both programs | time (first, second) |
|---:|---:|---:|---:|---:|---:|
| 65 | 4 | 523,900 | 175 | 38,464,459,800 | 144 s, 198 s |

The two programs agree on the count and on the entire coverage distribution (eleven values from 38
to 48). A run at \(N=72\) hit its 5-minute limit in the first program and was stopped. In the
second program `full()` rejected none of the 12,817,151 complete triples it built at \(N=65\). The first witness of each program at \(N=65\), \(A=\{0,1,3,7\}\),
\(X=\{0,9,14,22\}\), \(Y=\{9,27,37,48\}\) and \(A=\{0,5,13,22\}\), \(X=\{0,1,3,7\}\),
\(Y=\{1,30,40,54\}\), passes the accepted `cyclic_conditions` and the integer transversal test
`admissible` of `check_examples.py`. So do the first \(N=48\) witnesses of both programs. The
second program uses no masks, so its \(N=75\) result does not depend on this check.

## Reproduction

From this directory. Both programs need a C compiler (GCC or Clang). The first uses
`unsigned __int128`. The `.log` files are the outputs of these commands from the run recorded here.

```sh
gcc -O2 -o "$TMPDIR/akkk" admissible_kkk.c
gcc -O2 -o "$TMPDIR/akkkx" admissible_kkk_x.c
for nk in "12 2" "27 3" "48 4" "67 5" "71 5" "75 5" "79 5"; do "$TMPDIR/akkk" $nk; done    # admissible_kkk.log, about 2 min
for nk in "12 2" "27 3" "48 4" "75 5"; do "$TMPDIR/akkkx" $nk; done                        # admissible_kkk_x.log, about 3 min
"$TMPDIR/akkk" 80 5                                                                         # admissible_kkk_n80.log, 2-4 min
for p in akkk akkkx; do "$TMPDIR/$p" 65 4; done                                            # high_residue_k4.log, about 6 min
```

The first program prints the Sidon count, the orbit count, the labelled \((A,X)\) count, the
labelled triple count, the coverage and \(|X\cap Y|\) distributions, and the first witness found or
`no admissible triple`.
