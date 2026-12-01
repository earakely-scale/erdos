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

# Follow-up (t-ff5ef63222): more exclusions

Status of claims in this section: Theorems 1 and 2 are paper proofs
(no Lean). Every exclusion listed is produced by exact integer
computation in the scripts named, rerunnable offline (Python 3 +
sympy 1.12, a C++17 compiler).

## Literature (what is known, what is replication)

These objects are (n,k,0,2) almost difference sets, also called modular
Golomb rulers with n = k²−k+3, cyclic symmetric configurations n_k,
(n,k;1) difference packings and optimal OOCs. When d = n/3 they are
cyclic (n/3,3,k,1) relative difference sets.

- Nonexistence for k = 6…11: Buratti–Stinson, arXiv:2007.01908
  (Ars Math. Contemp. 2021), Theorem 2.3 and Table 1. Our search for
  k ≤ 11 is a replication.
- Nonexistence for k ≤ 15: Gordon, arXiv:2408.16721 v3, §III. Our
  k = 12, 13 searches below are **replications**, and k = 14, 15 are
  settled by Gordon, not by this work.
- Zhang–Lei–Zhang, IEEE Trans. Inform. Theory 52 (2006) 2052–2061
  (Theorems 11 and 22 in Nowak's survey, arXiv:1409.0114). Their
  Theorem 11 gives the projection equations used in Theorem 2 below, so
  Theorem 2 is theirs, specialised to our parameters. Their Theorem 22
  (with λ = 0, t = 2: if 3 | n then k or k−3 has the form x²+xy+y²) is
  the ternary condition behind the k ≡ 18, 58 (mod 300) progressions of
  the previous section. Those two progressions are therefore a special
  case of ZLZ.
- Possibly new here: Theorem 1 in the generality stated (self-conjugacy
  for every divisor w | n, including w = n prime) and the prime-modulus
  certificates at k = 8, 26, 131. The survey lists no self-conjugacy or
  Mann-type test for almost difference sets. We have not found one
  elsewhere either, but the literature check is not exhaustive.

## Exhaustive search extended to k = 12, 13 (replication of Gordon)

`search128.cpp` is `search.cpp` with the distance mask widened to
`unsigned __int128`, so distances up to 128 fit (n ≤ 257, k ≤ 16), and a
command line `kmin kmax [g]`. Its output for k = 2…11 is identical to
`search.log` (checked with diff). Its completeness argument is the one
above, unchanged.

- `search128_k12.log`: k = 12, n = 135, all 7 classes g: no set (≈ 51 s).
- `search128_k13.log`: k = 13, n = 159, g = 1, 3, 53: no set (≈ 4.3 CPU-min).

**No near-perfect set exists for 6 ≤ k ≤ 13** (computation; this
replicates Buratti–Stinson for k ≤ 11 and Gordon for k = 12, 13).
Our k = 14 runs (classes g = 1, 5) hit their wall-clock limits and did not
finish. k = 14 and 15 are nevertheless **not open**: Gordon §III excludes
them.

```sh
c++ -std=c++17 -O3 experiments/nearperfect/search128.cpp -o /tmp/s128
/tmp/s128 12 12   # and: /tmp/s128 13 13 ; /tmp/s128 14 14 1 ; /tmp/s128 14 14 5
```

## Theorem 1 (self-conjugacy obstruction, generalizing the prime one)

Notation: n = k(k−1)+3, D a near-perfect set with missing pair ±d, and
g = gcd(d, n). Let Ψ_u be the minimal polynomial of 2cos(2π/u). For odd e,
put G_e(T) = 1 + Σ_{i=1}^{(e−1)/2} S_i(T), with S_i as above, so that
G_e(X+X⁻¹)·X^{(e−1)/2} = 1+X+…+X^{e−1}. Then Ψ_u = ∏_{e|u, e>1} G_e^{μ(u/e)}.
A prime p is *self-conjugate mod w* if p^j ≡ −1 (mod w) for some j ≥ 1.

**Theorem 1.** Let w > 1 divide n, put u = w / gcd(w, g), and let p be
self-conjugate mod w. Assume k ≥ 4.
(a) If u = 1, then v_p(k−3) is even.
(b) If u > 1, then v_p(Ψ_u(k−1)) is even.

*Proof.* Let ζ be a primitive w-th root of unity, L = Q(ζ), and
A(Z) = Σ_{a∈D} Z^a. The difference identity above holds in Z[Z]/(Zⁿ−1),
and Zⁿ = 1 for Z = ζ^c. Take c with gcd(c, w) = 1, so ζ^c ≠ 1 and
Σ_{j<n} ζ^{cj} = 0. Hence α = A(ζ^c) ∈ Z[ζ] satisfies αᾱ = β with
β = k−1−η−η⁻¹ and η = ζ^{cd}. The root η has order exactly u. As c runs
over units mod w, η runs over all primitive u-th roots of unity
(units mod w surject onto units mod u). Choose c with η = ζ_u = e^{2πi/u}.

Since p ∤ w, p is unramified in L. The decomposition group of a prime
𝔓 | p is generated by Frobenius σ_p : ζ ↦ ζ^p, and σ_p^j = complex
conjugation. So every 𝔓 | p satisfies 𝔓̄ = 𝔓. Then
v_𝔓(ᾱ) = v_{𝔓̄}(α) = v_𝔓(α), and v_𝔓(β) = 2v_𝔓(α) is even for all 𝔓 | p.
The element β is nonzero: in case (a), β = k−3 ≠ 0. In case (b),
β is real and β ≥ k−3 > 0.

(a) β = k−3 ∈ Z, and v_𝔓(k−3) = e(𝔓|p)·v_p(k−3) = v_p(k−3).
(b) θ = η+η⁻¹ lies in K⁺ = Q(ζ_u + ζ_u⁻¹) ⊆ L, with minimal polynomial
Ψ_u of degree [K⁺:Q]. Thus N_{K⁺/Q}(k−1−θ) = Ψ_u(k−1). For primes 𝔮 | p
of K⁺, v_p(Ψ_u(k−1)) = Σ_𝔮 f(𝔮|p)·v_𝔮(k−1−θ). If this sum is odd, some
term f(𝔮|p)·v_𝔮 is odd, so v_𝔮(k−1−θ) is odd. For any 𝔓 | 𝔮 in L,
e(𝔓|𝔮) = 1, so v_𝔓(β) = v_𝔮(β) is odd, a contradiction. ∎

**Lemma (search filter).** If u > 2, p ∤ u, and p | Ψ_u(t) for an integer
t, then p ≡ ±1 (mod u). If moreover p is self-conjugate mod u, then
p ≡ −1 (mod u).
*Proof.* Modulo p, Ψ_u(t) ≡ 0 means some root x of X² − tX + 1 in F_{p²}
is a primitive u-th root of unity (Ψ_u(X+X⁻¹)X^{φ(u)/2} = Φ_u(X), and Φ_u
is separable mod p). Either x ∈ F_p, so u | p−1, or x^p = x̄ = x⁻¹, so
u | p+1. If p ≡ 1 (mod u) then p^j ≡ 1 ≢ −1 for all j. ∎
The filter is used only to skip primes that cannot contribute. Every
reported certificate is checked directly, so the filter affects which
certificates are found, never whether a reported one is correct.

The earlier prime obstruction is the special case w = m prime with
p ≡ −1 (mod m). The cases m | d and m ∤ d are u = 1 and u = m.

**Computation** (`obstruct.py`). For each k and each proper divisor g of
n, it tries w | n, w > 1, in increasing order. For u = 1 it factors k−3
exactly. For u > 1, if (k+1)^{φ(u)/2} < 10³⁰ it factors Ψ_u(k−1)
exactly. Otherwise it tests the primes p ≡ −1 (mod u), p ≤ 2·10⁵,
computing v_p(Ψ_u(k−1)) as Σ μ(u/e)·v_p(G_e(k−1)) with G_e evaluated
mod p¹² (with a guard against insufficient precision). It prints the first
certificate (w, u, p, v) found per class, or OPEN.
`obstruct_6_1000.log`: **Theorem 1 alone excludes 487 of the 995 values
6 ≤ k ≤ 1000**, for every missing pair. These include k = 8, 9, 13, 15, 17,
18, 24, 25, 26, 33, 34, 37, … Many further k have all
but one or two classes excluded.
Sanity check: for k = 4, 5, where sets exist, it reports every class
OPEN, as it must.

## Theorem 2 (projection / residue-count obstruction)

These are the projection equations of Zhang–Lei–Zhang (Nowak's survey,
Theorem 11) at our parameters. The proof is included to keep this file
self-contained.

**Theorem 2.** Let w | n and c_i = |{a ∈ D : a ≡ i mod w}|. Then
Σ_i c_i = k and, for every s mod w,
Σ_i c_i c_{i+s} = [s=0](k−1) + n/w − #{e ∈ {d, −d} : e ≡ s (mod w)}.

*Proof.* The left side counts ordered pairs (a, b) ∈ D² with a−b ≡ s
(mod w). The pairs with a = b number k and occur only for s = 0. The pairs
with a ≠ b correspond bijectively to their differences, which are the
nonzero residues mod n other than ±d, each once. Among the nonzero residues
mod n, those ≡ s (mod w) number n/w − [s=0]. Remove the ones equal to d or
−d (d ≢ −d since n is odd). ∎

`project.py` searches all nonnegative integer vectors (c_i) exhaustively.
It normalizes by rotation (translation of D), taking c_0 to be a maximum.
It prunes only by necessary conditions: partial autocorrelations over
assigned pairs are ≤ the target (all terms are ≥ 0), and the
sum-of-squares bound uses Cauchy–Schwarz on the unassigned slots. An empty
result is therefore a proof of nonexistence for that (k, g). A search that
hits its node budget is reported as inconclusive and never counted as an
exclusion. Checks: it finds residue vectors for the known sets: k = 3 with g = 1,
w = 3, and k = 4 with g = 1, 3, 5 and w = 3, 5. It excludes k = 6, g = 3 (w = 11) and
k = 7, g = 3, 9, 15 (w = 9), which the search confirms.

## Combined result for 6 ≤ k ≤ 60

*The 10⁵-node run.* `combine.py 6 60 25 100000` (log `combine_6_60.log`)
applies Theorem 1, then Theorem 2 for divisors w ≤ 25 of n with a budget
of 10⁵ nodes. It excludes 22 of the 55 values outright (k = 6, 8, 9, 13,
15, 17, 18, 24, 25, 26, 33, 34, 37, …). Together with our search for
k ≤ 13, the values left open *by that run* are 14, 16, 19, 20, 21, 22, 23,
27, 28, 29, 30, 31, 32, 35, 36, 38, 39, 40, 41, 42, 44, 47, 50, 51, 52, 53,
55, 56, 60 (29 values; the log lists the open classes g for each). This
list describes that run only, not the overall status.

*Overall status.* Two further facts remove values from that list:
- k = 14: excluded by Gordon §III (literature, not this work).
- k = 30: `combine.py 6 40 25 200000` excludes its last class g = 9 by
  Theorem 2 with w = 9 (the reviewer reproduced this run).

So **the values 6 ≤ k ≤ 60 still open overall are**

16, 19, 20, 21, 22, 23, 27, 28, 29, 31, 32, 35, 36, 38, 39, 40, 41, 42,
44, 47, 50, 51, 52, 53, 55, 56, 60 (27 values).

*Prime modulus.* The hard cases are prime n. For 6 ≤ k ≤ 60 these are
k = 8, 11, 20, 23, 26, 35, 38, 56 (n = 59, 113, 383, 509, 653, 1193, 1409,
3083). There only Theorem 1(b) with u = w = n applies, and it needs a prime
p ≡ −1 (mod n) with v_p(Ψ_n(k−1)) odd. In `obstruct_6_1000.log`, exactly
three prime-modulus values are excluded this way:

| k | n (prime) | p | p+1 = | v_p(Ψ_n(k−1)) |
|---|---|---|---|---|
| 8 | 59 | 353 | 6·59 | 1 |
| 26 | 653 | 15671 | 24·653 | 1 |
| **131** | **17033** | **102197** | **6·17033** | **1** |

The k = 131 certificate (n = 17033) is the largest found. It was checked
independently: p prime, p ≡ −1 (mod n), and
Ψ_n(130)² = Res(Φ_n, X²−130X+1) = (2 − V_n(130,1))/(−128), where V is the
Lucas sequence. Computing V_n modulo p⁴ gives v_p(Ψ_n(130)²) = 2. The
other 87 prime-modulus values of k ≤ 1000 (k = 11, 20, 23, 35, 38, 56, …)
have no certificate with p ≤ 2·10⁵. Searching larger p is the obvious next
step.

## Proved infinite families (carried forward)

The previous section proved three infinite arithmetic progressions of
excluded k, valid for every k in them and not only within the logs:
k ≡ 18 (mod 300), k ≡ 58 (mod 300) (both special cases of ZLZ Theorem 22),
and k ≡ 2 (mod 15), k ≡ 5 (mod 361), k ≡ 32 (mod 841). They are pairwise
disjoint, since modulo 3 they are k ≡ 0, 1, 2. So the excluded set of k
has **lower density at least 2/300 + 1/(15·361·841) = 2/300 + 1/4554015**
(a proof). The fraction 487/995 ≈ 49% for 6 ≤ k ≤ 1000 is a finite count
from `obstruct_6_1000.log`, not a density.

## Where this stops

There is no proof for all k ≥ 6. Rigorous status: no set for 6 ≤ k ≤ 15
(literature: Buratti–Stinson, Gordon; our search replicates k ≤ 13); none
for the 487 values of k ≤ 1000 in `obstruct_6_1000.log` (Theorem 1); none
for the further values marked EXCLUDED in `combine_6_60.log` and for
k = 30 (Theorems 1 and 2); none on the three proved progressions above
(lower density ≥ 2/300 + 1/4554015). Everything else is open. The
fraction 487/995 is a finite count, not a proved density.

Independent check: `spotcheck.py LOG UMAX` rechecks each Theorem 1
certificate with u ≤ UMAX: primality of p, self-conjugacy mod w, and
u = w/gcd(w, g). It recomputes v_p by a different route,
Res(Φ_u(X), X² − (k−1)X + 1) = Ψ_u(k−1)², using sympy's cyclotomic
polynomial and resultant. Results: `spotcheck.py combine_6_60.log 200`
checked 157 certificates, and `spotcheck.py obstruct_6_1000.log 60`
checked 6118 certificates. All were OK. Factor lists are iterated in
sorted order, so the logs are deterministic.

Reproduce (from the repository root, `cd experiments/nearperfect` first
for the Python scripts, since they import each other):

```sh
python3 obstruct.py 6 1000 200000 > /tmp/o.log && diff obstruct_6_1000.log /tmp/o.log
python3 combine.py 6 60 25 100000 > /tmp/c.log && diff combine_6_60.log /tmp/c.log
```

The [prime-modulus follow-up](prime_modulus/NOTES.md) gives a faster
certificate search and records 13 additional prime-modulus exclusions.
