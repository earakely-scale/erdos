# A polynomial level for the padded Möbius hosts

**[paper proof]** In MOBTERM's construction, translate the Erdős–Turán indices by their largest element before placing the pads. Every additive four-set touching a pad in the final vertex set then contains a pad edge. Both the pad-only and the mixed edge-free loads are zero, for pairs and for vertices. For every core in EP2's routing window, all sufficiently large final-table levels work, with a uniform cutoff of order $k^{4/3}$. The four recorded pairs, dummy and query order are those of [MOBTERM §1](MOBTERM.md).

**[exact computation]** Levels $8,8,8,10$ work for the routed cores at $k=3,5,7,9$. The test counts equal pair sums on the full final vertex set, including the dummy, independently of the proof about indices. It checks every rule-4 query and its inserted edges on all four rows, and also runs the accepted refiner through termination on the first three. [Checker](mobterm_lk.py) · [Log](mobterm_lk.log)

## 1. Choosing the level and the indices

Let $k\ge3$ be odd, $D=9(k+10)+2$, and $W_k=(3+9(k+12))D$. The hypothesis on the nonempty integer core $X$ is just $3D\le |x|<W_k$, the radial bounds in `ep2.embed_mobius`. Thus the padding statement applies whether or not the sites route a Möbius grid. The grid family starts at 3 since the closure of $M(1,1)$ is a loop. Write $W=\max_{x\in X}|x|$ and $n=|X|$. Edges on $X$ have sum 0 or 5, or length 1 or $D$. Each edge has a unique class since sites of small sum here have opposite signs and distance greater than $D$.

At integer level $L\ge7$ use $T_4=16L^2$, $T_5=1024L^3$ and $A=\lfloor L^{16}/12\rfloor$. For each of the four classes $c$ with $x_c$ edges on $X$, take $m_c=(T_4-x_c)_+$ pad pairs, $m=\sum_c m_c$. Take the first $m$ indices
$$
e_j=2pj+(j^2\bmod p)+1,\qquad 0\le j<m,
$$
where $p$ is the least prime at least $m$. Put $h=\max_j e_j$ (zero if $m=0$). Use $t_j=h+e_j$ and $B=4(W+D)+1$. For $t=t_j$, use the following pad pairs, in MOBTERM's class order.

| class | pair |
|---|---|
| sum 0 | $(-Bt,Bt)$ |
| sum 5 | $(5-Bt,Bt)$ |
| length 1 | $(Bt,Bt+1)$ |
| length $D$ | $(Bt,Bt+D)$ |

For unordered pairs of distinct sites in $X$, let $r_s$ be the largest sum multiplicity and $r_d$ the largest positive-difference multiplicity (zero for empty pair lists). Set $R=r_s+r_d$ and
$$
H=\max(W,343+D,2Bh+D).
$$
Use the **first** integer $L\ge7$ with
$$
R<T_4,\qquad (n-1)R<3T_5,\qquad 4H<A. \tag{1}
$$
Here $m,h,H$ are recomputed at the trial level. The last test implies MOBTERM's placement check $3\max|\mathrm{pad}|<A$, and also separates the recorded sites from the core and pads. Section 4 gives a closed-form upper bound on the search.

## 2. What can meet a pad [paper proof]

The positive indices $t_j$ are Sidon and satisfy $\max t_j<2\min t_j$ when nonempty. Indeed, equality of two sums of $e_j$'s first gives equality of the two index sums over the integers, since the difference of the two residue sums has magnitude less than $2p$. Reduction modulo $p$ gives equality of the sums of squares too. For odd $p$ the sum and product recover the unordered pair of roots in the field. For $p=2$ the two indices available are 1 and 6, which are Sidon. Translation preserves this property, and the translated indices lie in $[h+1,2h]$.

An additive four-set consists of four distinct sites with $a+b=c+d$. On $X$ and the pads write a site as $Bu+v$. A core site has $u=0$ and $v=x$. A pad site has $u=\pm t_j$ and $|v|\le D$. The absolute value of the signed sum of the four remainders is less than $B$, so the signed sum of the digits $u$ must vanish. Transfer the signs to obtain an equality of positive indices, omitting zeros. At most four occurrences are available. Two terms on one side already exceed any single term on the other, so the numbers of terms must agree. With one per side the indices are equal. With two per side Sidonicity gives equality of the two multisets, including repetitions.

Consequently each pad index used occurs at least twice. Its two distinct sites constitute the designated pad edge. This argument includes pads of different classes. A four-set with two core sites and one complete pad must use that pad's small sum or length, since the other invariant has magnitude greater than $2W$. Two complete pads can form a four-set only in the same class. To cancel its own digit, a sum pad needs its endpoints on the same side of the sum equality and a length pad needs them on opposite sides. This forces the other pad's type and then equality of its small sum or length. Conversely every such choice gives a four-set.

Section 3 excludes the dummy from every four-set. In $U=C\setminus I$ the two counts are therefore
$$
Q_{\rm mixed}=\sum_c m_c x_c,\qquad Q_{\rm pad}=\sum_c {m_c\choose2}.
$$
Every one contains an edge. In particular the pad-only pair bound is 0 and the pad-only vertex bound is $f(k,L)=0<T_5$. Mixed edge-free four-sets have the same bounds. The original untranslated indices can have nonzero pad-only loads, as measured in [MOBTERM §2](MOBTERM.md).

For a fixed pair $a,b\in X$, a completing pair has either sum $a+b$ or length $|a-b|$. There are at most $R$ choices even before requiring an edge-free four-set. For a fixed vertex, summing this pair bound over the other $n-1$ sites counts each incident four-set three times. The loads on all of $U$ are therefore at most $R$ and $\lfloor(n-1)R/3\rfloor$ once the designated edges are present.

## 3. The four queries [paper proof]

In centred coordinates the original recorded pairs $I$ are
$$
(-A,A),\quad(-2A-7,2A+12),\quad(-3A-49,-3A-48),\quad
(-4A-343,-4A-343+D).
$$
The smallest site is $-4A-343$ and the two largest sites apart from the dummy are $2A+12,A$. The dummy $L^{16}-4A-344\ge8A-344$ exceeds the sum of those two largest sites minus the smallest, $7A+355$, by (1). Hence it belongs to no four-set. Translating the host so its minimum is 1 and its maximum is $L^{16}$ respects all sum equalities and the order of the queries.

View the recorded sites as $aA+b+cD$. Core and pad sites have high digit 0. Condition (1) ensures that the signed sum of any four low parts has magnitude less than $A$, even allowing repeated sites. The high digits must therefore cancel separately. This has three consequences.

1. **The target is Sidon.** For reproducibility, the triples $(a,b,c)$ are $(-1,0,0),(1,0,0),(-2,-7,0),(2,12,0),(-3,-49,0),(-3,-48,0),(-4,-343,0),(-4,-343,1)$. The 36 unordered pair sums with repetition are distinct as triples. Among two sums $(a,b,c),(a,b',c')$ with $c\ne c'$, the positive integral values $(b'-b)/(c-c')$ are exactly $1,252,253,254,282,283,287,288,331,336$. This finite arithmetic is also asserted in the checker. None is $11\pmod {18}$, the residue of $D$ for odd $k$.
2. **Each recorded pair sees exactly its intended complements.** With two other unrecorded sites, only the small invariant (sum 0 or 5, length 1 or $D$) can be matched. On these sites the pairs with that invariant are exactly the designated $X$ and pad pairs. For a small sum or length, pad digits must cancel, requiring the same index at both ends. With one other recorded site and one unrecorded site $z$, matching the small invariant is impossible by the high digit. For the first recorded pair, matching its large length $2A$ forces $z=-7$ or $12$. For the second, matching $4A+19$ forces $z=-324$ or $D-324$. These have magnitude less than $3D$ for $D\ge119$, and so belong to neither $X$ nor the pads. The last two recorded pairs have large sums with high digits $-6$ and $-8$, absent from all possible single partners. Two further recorded sites are excluded by Sidonicity.
3. **No competing pair containing a recorded site is heavy.** A four-set cannot have just one recorded site. If it has exactly two, they must be an intended pair, since only its two members have high digits of the same absolute value. For a pair consisting of one recorded and one unrecorded site, choose another record (at most seven choices). For two records from different intended pairs, choose a third record (at most six). Each fixed triple permits at most three completing sites. Either competing load is at most $21<T_4$.

Initially the intended pairs are eligible, each having $x_c+m_c\ge T_4$ complements. Each has a first site below every unrecorded site. The lexicographically first eligible pair is therefore the first remaining intended pair. Rule 4 records it and inserts precisely its class of edges. Previous classes cannot invalidate a later intended quadruple since their edges have disjoint classes and do not meet a recorded site. Throughout, the graph on $X$ has degree at most six (two sum partners and at most four length partners), the pads have degree at most one and the dummy is isolated. Thus rule 1 is ineligible, and rules 2 and 3 have no stored triples. Rule 4 has priority over rule 5. Induction gives four Yes answers. After the fourth, §2 and (1) make rules 4 and 5 ineligible. The terminal graph is the induced four-relation graph on $X$, disjoint pad edges, and the isolated dummy.

## 4. A uniform polynomial cutoff [paper proof]

Let $L_0(k)$ be the least integer satisfying $L\ge8(W_k+1)^{2/3}$. Every $L\ge L_0(k)$ satisfies (1). Indeed $n\le2W_k+1$, $r_s\le n/2$ and $r_d\le n$, so $R\le3(W_k+1)$ and $(n-1)R\le6(W_k+1)^2$. These give the first two strict tests.

For the third, $m\le4T_4=64L^2$. Bertrand's postulate gives $p\le128L^2$ (also for $m\le2$). Each $e_j\le2p^2$, so $2h\le 2^{16}L^4$. As $B\le6(W_k+1)$ and $343+D\le2W_k$, this gives $H\le2^{19}(W_k+1)L^4$. Now $L^{12}\ge8^{12}(W_k+1)^8>2^{25}(W_k+1)$, hence $L^{16}>12(4H+1)$. This proves the strict floor inequality and terminates the search. Since $W_k=O(k^2)$, both the first passing level and the uniform cutoff are $O(k^{4/3})$. The use of Bertrand here is the standard positive-integer form, also proved as `Nat.exists_prime_lt_and_le_two_mul` in pinned Mathlib.

**The remaining terminal estimates [paper proof].** Write $N_U=n+2m+1$. At every $L\ge L_0(k)$ we have
$$
N_U\le130L^2,\qquad 2\max(r_s,4)+3\le J,\qquad
\max(r_d,4)+1\le J,\qquad J=12L^2.
$$
These follow from $n+1\le2(W_k+1)$ and $m\le64L^2$. The checker tests all three separately at the smaller levels in §5.

For (T3), fix a sum or a positive difference of a nonedge pair without the dummy. Its high digit at scale $B$ is unique by the remainder bound of §2. Digit zero gives only core pairs, since the two sites of a single pad form an edge. Otherwise its absolute value is a positive index difference (less than $h$), a single index (in $[h+1,2h]$), or a sum of two indices (greater than $2h$). The intervals are disjoint. In the first and last cases Sidonicity fixes the two pad indices, giving at most four pairs of endpoints. In the single-index case each of its two endpoints has at most two core partners at the specified length, and at most one for a specified sum. The dummy adds at most one pair to either multiplicity. Thus every independent seed has ordered sum multiplicity at most $2\max(r_s,4)+3$, including a possible diagonal, and positive difference multiplicity at most $\max(r_d,4)+1$.

For (T0), $N_U\le24L^8$ and $8L\le12|C|$ since the sum-zero class alone is a matching of size at least $T_4$. For (T2), summing the terminal vertex-load bound gives at most $N_UT_5/4\le Q_4=24L^{11}$ edge-free four-sets. Progressions in (T2′) number at most $N_U^2\le1040 L^{25/2}$. The excess in (T3) is at most $\binom{N_U}{2}\le4Q_4$, and (T4) permits discarding all $N_U^2\le96\cdot24^3 L^{14}$ possible incidences. These inequalities follow from $N_U\le130L^2$ and $L\ge7$. Section 3 gives (T1) and the recorded origin (T5) of each edge. [Terminal estimates and parameter definitions](../upper-marginal-sharp/terminal/NOTES.md)

## 5. Finite checks and scope

**[exact computation]** The checker builds EP2's actual sites, imports `mobterm.build`, shifts the pads and checks the digits and Sidon differences. Independently it sorts *all* unordered pair sums of $U$ and computes $\sum_s\binom{r(s)}2$. Two different pairs with a common sum necessarily have four distinct sites. Subtracting the core-only count gives exactly the two counts of designated edge-containing four-sets in §2. The calculation uses signed 64-bit integers with explicit range checks.

For the query trace the checker enumerates every completion of every two recorded sites. Every four-set containing a record is covered by this enumeration (§3). It checks eligibility in lexicographic order, the complete set of edges inserted by each query, the degree and the two terminal-load inequalities. At $k=3,5,7$ it additionally checks the shifted input using the unmodified `reach_fastrefine.refine`, including every edge's origin. At $k=9$ the query trace and the independent four-set count certify the outcome.

| $k$ | $L$ | $n$ | pad pairs | pair load upper bound / $T_4$ | vertex load upper bound / $T_5$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 8 | 161 | 3929 | 130 / 1024 | 6933 / 524288 |
| 5 | 8 | 487 | 3589 | 393 / 1024 | 63666 / 524288 |
| 7 | 8 | 989 | 3065 | 839 / 1024 | 276310 / 524288 |
| 9 | 10 | 1667 | 4661 | 1479 / 1600 | 821338 / 1024000 |

**[Cited consequence]** At $k=9$ the full terminal graph consequently has $\nu_{\rm nhp}=1$ and $\tau_{\rm nhp}\ge4$. The core has a family with hitting number 4, each member certified non-h-perfect, and any two odd cycles meet. Every hitting set for all minimal non-h-perfect induced subgraphs meets each family member. The other components are single edges and one vertex. [EP2 §§2–3](EP2.md) · [EP3 §2](EP3.md)

**[open]** An all-$k$ Möbius subdivision still needs the embedding step. The padding theorem applies to any such core in the routing window. Whether the earlier covering stages supply these final-refinement inputs remains open. [EP2 §5](EP2.md) · [MOBTERM §4](MOBTERM.md)

For the underlying Sidon problem, Phal–Gemini prove an upper bound below $\sqrt N$ (Formal Conjectures PR 8984). Bailleul–Riblet (arXiv:2605.03181) prove the $1/(3\sqrt3)$ lower coefficient. The earliest proof of $2/(3\sqrt3)$ in the supplied references is the sidon-palomar report of 3 October 2026. Park gives a further proof (Zenodo 10.5281/zenodo.24528338). These are the offline reading copies for #530. This note concerns the final refiner's graphs.

Run from this directory with NumPy and SciPy installed (the imported EP2 module loads SciPy).

```sh
python3 -B mobterm_lk.py > /tmp/mobterm_lk.log
cmp /tmp/mobterm_lk.log mobterm_lk.log
```

Two complete runs took 3 min 49 s and 3 min 47 s, each below 8 GiB peak RSS. Both outputs matched the saved log byte for byte.
