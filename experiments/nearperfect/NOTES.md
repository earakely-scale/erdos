# Cyclic Sidon sets missing one pair of differences

Let \(n=k(k-1)+3\). A near-perfect set \(D\subseteq\mathbb Z_n\) has \(k\)
elements and its ordered nonzero differences run through every nonzero
residue except \(\pm d\) exactly once. Equivalently, at these parameters it
is a modular Golomb ruler. Indeed, with no repeated ordered differences,
there are exactly two missing residues, and negation exchanges them because
\(n\) is odd.

## Exhaustive computation

The search finds sets at \(k=3,4,5\) and none at \(6\le k\le11\). This
independently reproduces the corresponding existence entries of
[Buratti and Stinson, Theorem 2.3](https://arxiv.org/abs/2007.01908).
The two degenerate positive sizes \(k=1,2\) also have examples.

| \(k\) | \(n\) | normalized \(d\) | witness |
| --- | --- | --- | --- |
| 1 | 3 | 1 | \(0\) |
| 2 | 5 | 1 | \(0,2\) |
| 3 | 9 | 1 | \(0,2,5\) |
| 4 | 15 | 1 | \(0,2,5,9\) |
| 4 | 15 | 3 | \(0,1,5,7\) |
| 4 | 15 | 5 | \(0,1,3,7\) |
| 5 | 23 | 1 | \(0,2,6,15,18\) |

The table lists one witness for each successful normalized missing pair.
The log also counts all sets under the normalization below.

**Completeness of the search.** Write \(g=\gcd(d,n)\). Multiplication by a
unit modulo \(n\) takes \(d\) to \(g\). In detail, \(d/g\) is invertible
modulo \(n/g\), and its inverse can be lifted to a unit modulo \(n\).
Choose the lift to be \(1\) modulo each prime dividing \(n\) but absent
from \(n/g\), using the Chinese remainder theorem. The search therefore
covers every possible missing pair by testing each proper divisor \(g\)
of \(n\), including \(1\).

With \(g\) fixed and \(k\ge2\), set \(e=2\) if \(g=1\) and \(e=1\)
otherwise. The ordered difference \(e\) is present, so translation of
its unique ordered pair gives a set containing \(0,e\). Start at those
marks and take all possible additional marks in increasing order.
For each unordered pair of marks, the mask records its undirected
distance \(\min(|a-b|,n-|a-b|)\). This represents the two ordered
differences \(\pm(a-b)\). The bit for \(g\) starts occupied. Adding a mark
fails exactly when it makes a forbidden or repeated distance among
the chosen marks. A failed candidate cannot become valid as more
marks are added. A branch with too few remaining candidates also
cannot reach \(k\). These two tests preserve every possible completion.
At size \(k\) the distinct distances fill every bit other than the
reserved one, by counting. For \(k=1\), the singleton \(\{0\}\) suffices.

**Independent check.** The Python verifier enumerates every size-\(k\)
subset containing \(0\) for \(1\le k\le6\) with plain combinations.
It tests directed residues directly and determines the missing pair
after completing a subset. If \(k\ge 2\), for each literal missing pair
the unique ordered pair of difference \(e\) gives one anchored set per
translation orbit. The action on these sets is free because a translation
preserving the set must fix that unique ordered pair. There are exactly
\(k\) translates per orbit containing \(0\), one for each mark sent to
\(0\). The same orbit count for \(k=1\) holds directly. Unit multiplication
gives equal counts for each literal missing pair with gcd \(g\). The
verifier compares the counts grouped by gcd using these factors. It
also checks every logged witness and verifies that every \((k,g)\)
case through \(k=11\) appears in the search log.

Reproduce both logs offline from the repository root.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic experiments/nearperfect/search.cpp -o /tmp/nearperfect
/tmp/nearperfect > /tmp/nearperfect.log
diff -u experiments/nearperfect/search.log /tmp/nearperfect.log
python3 experiments/nearperfect/verify.py > /tmp/nearperfect-verify.log
diff -u experiments/nearperfect/verify.log /tmp/nearperfect-verify.log
```

## A prime-divisor obstruction

The following is a paper proof. Write \(v_p\) for the \(p\)-adic
valuation. For an odd prime \(m\) let \(h=(m-1)/2\) and define
\[
 S_0(T)=2,\qquad S_1(T)=T,\qquad S_{i+1}(T)=T S_i(T)-S_{i-1}(T),
 \qquad F_m(T)=1+\sum_{i=1}^{h} S_i(T).
\]
Suppose \(D\) is near-perfect with \(k\ge6\). For any odd prime \(m\mid n\)
and prime \(p\equiv-1\bmod m\), the following valuations must be even
whenever the argument is nonzero.

- If \(m\mid d\), then \(v_p(k-3)\) is even.
- If \(m\nmid d\), then \(v_p(F_m(k-1))\) is even.

**Proof.** Put \(A(Z)=\sum_{a\in D} Z^a\) using the representatives
\(0,\dots,n-1\). The difference count gives the identity
\[
 A(Z) A(Z^{-1})=k-1+\sum_{j=0}^{n-1}Z^j-Z^d-Z^{-d}\pmod{Z^n-1}.
\]
The recurrence gives \(S_i(X+X^{-1})=X^i+X^{-i}\) by induction, hence
\(\Phi_m(X)=X^h F_m(X+X^{-1})\), where
\(\Phi_m(X)=1+X+\cdots+X^{m-1}\).

In \(\mathbb F_{p^2}\) there is an element \(u\) of order \(m\) by
cyclicity of the multiplicative group and \(m\mid p+1\). Its conjugate
\(u^p\) is \(u^{-1}\), so \(t_0=u+u^{-1}\) lies in \(\mathbb F_p\).
The \(m-1\) primitive roots give \(h\) distinct traces. Two roots of
unity with the same trace must be a root and its inverse, as both
satisfy \(X^2-t_0 X+1=0\). Thus \(F_m\) has \(h\) distinct roots in
\(\mathbb F_p\), all simple because it is monic of degree \(h\).

In the case \(m\mid d\), choose any such trace \(t_0\). For \(m\nmid d\),
if \(v_p(F_m(k-1))>0\), choose \(t_0=k-1\bmod p\). Let \(v\) denote
the positive valuation in the relevant case and take \(r=v+1\). Lift
\(t_0\) to a root \(t\) of \(F_m\) modulo \(p^r\). At every step from
\(p^i\) to \(p^{i+1}\), replacing a lift \(b\) by \(b+jp^i\) changes
\(F_m(b)\) by \(jp^i F_m'(b)\) modulo \(p^{i+1}\). The derivative is
invertible modulo \(p\), so one choice of \(j\bmod p\) gives a root
at the next modulus.

Work in \(R=(\mathbb Z/p^r)[X]/(X^2-tX+1)\), with \(x\) the image of
\(X\). Its reduction modulo \(p\) is a field. In fact the two roots
modulo \(p\) have order \(m\), while \(\mathbb F_p^\times\) has order
\(p-1\), coprime to \(m\). The element \(x\) is a unit with
\(x+x^{-1}=t\). The displayed identity for \(\Phi_m\) gives
\(\Phi_m(x)=0\), so \(x^m=1\). The map \(x\mapsto x^{-1}\) defines an
involution fixing scalars since \(x^{-1}\) satisfies the same quadratic.
Write it as \(\alpha\mapsto\bar\alpha\).

When \(m\mid d\), evaluate the difference identity at \(Z=x\).
When \(m\nmid d\), take \(Z=x^a\) for \(ad\equiv1\bmod m\).
In both cases \(Z^n=1\) and \(Z-1\) is a unit because it is nonzero
in the field \(R/pR\) and \(pR\) is nilpotent. Thus the geometric
sum vanishes. For \(\alpha=A(Z)\), the identity gives
\(\alpha\bar\alpha=k-3\) in the first case and
\(\alpha\bar\alpha=k-1-t\) in the second. In the second case, the
factorization
\[
 F_m(k-1)-F_m(t)=(k-1-t)Q
\]
has \(Q=F_m'(t_0)\bmod p\), a unit. Thus \(k-1-t\) has exact
divisibility \(p^v\) in \(R\), as does \(k-3\) in the first case.

Since \(R\) is free over \(\mathbb Z/p^r\) on \(1,x\), every nonzero
\(\alpha\) of exact divisibility \(p^s\) can be written \(p^s\beta\)
with \(\beta\) nonzero modulo \(p\). Then
\(\beta\bar\beta\) is nonzero modulo \(p\) because \(R/pR\) is a
field and the involution descends to it. Therefore a nonzero product
\(\alpha\bar\alpha\) has exact divisibility \(p^{2s}\). The evaluated
product above is nonzero and has exact divisibility \(p^v\), proving
that \(v\) is even. Valuation zero already satisfies the assertion.

### Consequences

- For \(k\equiv18\) or \(58\bmod 300\), \(3\mid n\).
  If \(3\nmid d\), use \(F_3(k-1)=k\) and \(v_2(k)=1\).
  If \(3\mid d\), use \(v_5(k-3)=1\). Both primes are \(2\bmod3\).
  Hence no missing pair is possible in either progression.
- If \(k\equiv2\bmod15\), \(k\equiv5\bmod361\), and
  \(k\equiv32\bmod841\), then \(5\mid n\) and \(3\nmid n\).
  If \(5\nmid d\), use \(F_5(k-1)=k^2-k-1\equiv19\bmod19^2\).
  If \(5\mid d\), use \(k-3\equiv29\bmod29^2\).
  Both primes are \(4\bmod5\). The three moduli are pairwise coprime,
  so this excludes another infinite progression for every missing pair.
- For \(k=26\), the modulus \(n=653\) is prime.
  With \(m=653\), \(p=15671=24m-1\) is prime and the recurrence gives
  \(F_{653}(25)\equiv225p\bmod p^2\).
  The verifier checks the two primality claims by trial division and
  the modular residue by the displayed recurrence. Every nonzero
  \(d\) is in the case \(m\nmid d\), so the odd valuation excludes it.

The paper proof and the computed certificate at \(k=26\) have no Lean
formalization here. For \(k\ge12\), this work excludes any \((k,d)\)
with an odd valuation in the applicable clause for some \(m,p\).
The remaining cases are the \(k\ge12\) and missing pairs \(\pm d\)
for which no such obstruction has been established. This includes
prime-modulus cases beyond the finite search for which we found no
certificate, such as \(k=20\), \(n=383\). A uniform exclusion for
\(k\ge6\) remains open in this work.
