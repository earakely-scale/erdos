# The maximum additive energy of \(h\) binary labels

Fix an ordered basis of \(V=\mathbb F_2^d\) and read a word \(x\) as
the integer \(\sum_{i=0}^{d-1}2^i x_i\). Write \(I_h=\{0,\ldots,h-1\}\)
for the first \(h\) words, with \(I_0=\varnothing\). Addition of words is
bitwise XOR. For \(X\subseteq V\), put \(n_w=|X\cap(X+w)|\) and
\(E(X)=\sum_{w\in V}n_w^2\).

**Theorem.** For every \(0\le h\le 2^d\), the maximum of \(E(X)\) over
sets of \(h\) words is \(F(h)=E(I_h)\). This value is independent of
\(d\). It satisfies \(F(0)=0\) and, for \(h>0\),
\[
 F(h)=M^3+6Mr^2+F(r),\qquad M=2^{\lfloor\log_2 h\rfloor},\quad r=h-M.
\]
Consequently \(F(h)<h^3\) at every positive non-power of two. For a
real set \(C\) with \(h\) distinct binary labels preserving equal sums,
the intrinsic sextuple count satisfies \(T(C)\le F(h)\).

## Energy under compression

The count \(n_w\) is the number of ordered pairs in \(X^2\) with sum
\(w\). Thus \(E(X)\) counts ordered quadruples from \(X\) with sum zero.
Entries may repeat.

Fix a nonzero direction \(z\). Let \(j\) be its highest set bit and
\(H=\{u:u_j=0\}\). Every word has a unique expression \(u+bz\) with
\(u\in H\) and \(b\in\mathbb F_2\). In the fibre over \(u\), record the
set of allowed bits \(S_u=\{b:u+bz\in X\}\). Compress every singleton
to \(\{0\}\), retaining both the empty and the full fibres. This
preserves \(|X|\).

Fix an ordered quadruple \(u_1,u_2,u_3,u_4\in H\) with sum zero. Its
zero-sum lifts are exactly the choices \(b_i\in S_{u_i}\) with even
parity. A base quadruple with nonzero sum has no zero-sum lifts, by the
direct sum \(V=H\oplus\langle z\rangle\).

- An empty fibre in any position gives zero lifts before and after compression.
- If every fibre is nonempty and \(k\ge1\) positions have full fibres,
  the other bits are forced. Choose \(k-1\) free bits arbitrarily.
  The last bit is determined by parity, giving \(2^{k-1}\) lifts both times.
- With four singleton positions there is at most one lift. After compression
  all four bits are zero, giving exactly one lift.

This counts choices independently at each position even when some \(u_i\)
coincide, as required for ordered quadruples with repetitions. Summing
over base quadruples proves that compression cannot decrease \(E\).

For example, in \(\mathbb F_2^3\) the direction \(z=7\) takes
\(\{0,1,2,4\}\) to \(\{0,1,2,3\}\). The original set has \(n_0=4\)
and six nonzero shifts with overlap two, giving energy \(40\). The image
is a four-point subspace with energy \(64\).

In each fibre \(u\) is the smaller word, since \(j\) is the highest bit
where \(u\) and \(u+z\) differ. Every compression that changes \(X\)
strictly decreases the nonnegative integer \(\sum_{x\in X}x\), with the
summands read as word indices. Repeat any changing compression until
none remains. If a smaller word \(x\) were missing below a present word
\(y\), compression in direction \(z=x+y\) would move the singleton
\(y\) to \(x\). Hence the terminal set is \(I_h\). Its energy is at least
the energy of the starting set, and \(I_h\) itself attains the maximum.
Extending the basis by higher zero coordinates preserves every
zero-sum quadruple of \(I_h\), proving independence of the ambient dimension.

## Evaluating the maximum

For \(M=2^k\), \(I_M\) is the subspace on the lowest \(k\) bits.
Any three entries from it determine a fourth, so \(E(I_M)=M^3\).
For \(0<r<M\), the remaining \(r\) words of \(I_{M+r}\) are
\(e_k+I_r\), where \(e_k\) has only bit \(k\) set. A zero-sum quadruple
uses this upper coset in zero, two or four positions. The first case
gives \(M^3\) choices. In the second case choose the two positions in
six ways, their entries in \(r^2\) ways, and the first of the two lower
entries in \(M\) ways. The fourth entry is then uniquely determined and
belongs to \(I_M\), since the two upper bits cancel. For four upper
entries, translation by \(e_k\) gives exactly the quadruples of \(I_r\).
These counts prove the recurrence, including \(r=0\) by the subspace case.

For any \(r\)-point set, its first three entries specify at most one
fourth entry of a zero-sum quadruple, so \(F(r)\le r^3\). Subtraction gives
\[
 h^3-F(h)=3Mr(M-r)+r^3-F(r).
\]
The first term is strictly positive for \(0<r<M\). Together with the
empty set and the full subspaces this accounts for every cardinality.

The neighbors of a power of two also admit direct overlap counts. Remove
one point from a subspace of size \(M\). Its zero shift has overlap
\(M-1\), and each of its \(M-1\) nonzero internal shifts has overlap
\(M-2\). Adjoin one external point to the full subspace instead. Its zero
shift has overlap \(M+1\), the nonzero internal shifts have overlap \(M\),
and each of the \(M\) shifts in the new coset has overlap two.
Every other shift has overlap zero in both examples.

## The real sextuple count

Let \(C\subset\mathbb R\) be finite, and let \(f:C\to V\) be injective.
Assume \(a+b=c+d\) implies \(f(a)+f(b)=f(c)+f(d)\) for all entries of
\(C\), including doubles. Write \(r_C^-(t)\) and \(r_C^+(t)\) for the
ordered difference and sum multiplicities. Injectivity identifies the
ordered pairs in \(C\) with those in \(f(C)\), so the number of pairs
with label sum \(w\) is \(n_w\) for \(X=f(C)\). The accepted weighted-pair
theorem and the compression bound give
\[
 T(C)=\sum_{a,b\in C} r_C^-(a-b)\,r_C^+(a+b)
 \ \le\ E(f(C))\ \le\ F(|C|).
\]
The recurrence is sharp for the **label energy**, even for labels on real
sets. Indeed,
realize a binary word \(x\) as \(p(x)=\sum_i x_i3^i\) and label \(p(x)\)
by \(x\). Pair sums have ternary digits in \(\{0,1,2\}\) without carries,
so equal real sums have equal coordinate sums and hence equal binary
label sums. Taking \(x\in I_h\) realizes \(E(f(C))=F(h)\) for every \(h\).
[Weighted-pair theorem, §3](WEIGHTED_PAIRS.md#3-the-intrinsic-six-variable-count) ·
[Lean proof of the first inequality](../../../../ErdosSwarm/Erdos530WeightedPairs.lean)

For \(h=7\) this construction gives \(C=\{0,1,3,4,9,10,12\}\) with
labels \(0,\ldots,6\) in that order. Its image omits one word in
\(\mathbb F_2^3\), so \(n_0=7\) and \(n_w=6\) for \(w\ne0\).
Grouping ordered real pairs by \(w=f(a)+f(b)\) gives the following counts.

| \(w\) in word order | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(n_w^2\) | 49 | 36 | 36 | 36 | 36 | 36 | 36 | 36 | 301 |
| Contribution to \(T(C)\) | 49 | 36 | 36 | 32 | 36 | 32 | 32 | 36 | 289 |

For example, the pairs at \(w=3\) have unordered endpoints
\(\{0,4\},\{1,3\},\{10,12\}\). The signed gaps \(\pm4\) each occur once
and \(\pm2\) each occur twice. The sums \(4,22\) have multiplicities
four and two. The contribution is \(2(1\cdot4+2\cdot4+2\cdot2)=32\).
Thus a maximizer of label energy can have \(T(C)<F(h)\). At \(h=6\)
the first six digit points give \(T(C)=E(f(C))=F(6)=168\).

## Verification and sources

The compression theorem, recurrence and strict deficit have paper proofs
above. The implication \(T(C)\le E(f(C))\) has an existing Lean proof in
the weighted-pair module. The exact checker counts ordered pairs on every
subset in dimensions zero through four. At each cardinality it compares
the observed maximum, the initial segment's energy, a separate count by
ordered triples and the recurrence. It tests every nonzero compression
for energy, cardinality and descent, and checks that the initial segments
are exactly the common fixed points. There are 65,814 subsets, including
all five empty sets, and 984,884 subset/direction pairs. Energy increases
strictly in 245,576 of those pairs. The checker also compares the
recurrence with the direct overlap formulas at \(2^k-1,2^k,2^k+1\)
for \(0\le k\le512\). For the six- and seven-point real sets it calls
the accepted checker to enumerate the ordered sextuples. Run from the
repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check_max_label_energy.py
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check_weighted_pairs.py
scripts/check.sh
~~~

For the Erdős #530 context, Bailleul and Riblet use cyclic compression and
a Singer covering for the lower coefficient \(1/(3\sqrt3)\). The October
2026 sidon-palomar report contains the earliest proof of \(2/(3\sqrt3)\)
found in the offline collection. Park also proves that lower coefficient.
Phal and Gemini give an upper coefficient strictly below one. Literature
checking was limited to the local collection.
[Bailleul–Riblet](https://arxiv.org/abs/2605.03181) ·
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) ·
[Park](https://doi.org/10.5281/zenodo.24528338) ·
[Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
