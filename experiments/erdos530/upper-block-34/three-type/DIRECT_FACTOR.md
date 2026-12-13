# Exact shift-2 tilings in abelian groups with a large cyclic factor

The accepted cyclic theorem rules out balanced exact tilings in
\(\mathbb Z/3k^2\mathbb Z\). Its shift argument only needs elements of
distinct prime orders, so it extends to every finite abelian group with
large enough cyclic direct factors. [Cyclic theorem, Lemmas 1 and 2](EXACT_CYCLIC.md)

For a finite abelian group \(G\) and a prime \(p\), let \(p^{E_p}\) be the
exponent of the \(p\)-primary component of \(G\). This is the order of
its largest cyclic direct factor at \(p\).

**Theorem.** Let \(G\) be a finite abelian group of order \(N=3k^2\),
\(k\ge2\). Suppose some nonempty set \(P\) of primes dividing \(N\)
satisfies
\[
 k>3\cdot2^{|P|-1}
 \qquad\text{and}\qquad
 \prod_{p\in P}p^{E_p}>3k\cdot2^{|P|-1}.
 \tag{5}
\]
Then \(G\) has no balanced three-type system satisfying (i) and the
exact tiling (T).

**Corollary (prime powers).** Let \(k=p^a\) with \(p\ge5\) prime and
\(a\ge1\). If the \(p\)-primary component of \(G\) has exponent
\(p^e\) with \(e>a\), then \(G\) has no balanced system satisfying (i)
and (T). For these \(k\), condition (5) holds for some \(P\) exactly
when \(e>a\). For \(k=2^a\) and \(k=3^a\) it holds exactly when
\(a\ge2\) and \(e\ge a+2\).

For \(a\ge2\) the corollary includes noncyclic groups, such as
\(C_3\times C_{p^{e}}\times C_{p^{2a-e}}\) for \(a<e<2a\). At
\(k=25\) the new group is \(C_3\times C_{125}\times C_5\). For \(a=1\),
\(e>1\) forces the cyclic group. The groups of exponent \(p\) at
\(k=p\), \(C_3\times C_p^2\), are the separate mixed-character problem
of t-b8e3815200.

All statements here are paper proofs about exact tilings in finite
abelian groups. Section 4 explains how they differ from ordinary
admissibility and from the integer problem. The checker is
[direct_factor.py](direct_factor.py), with log [direct_factor.log](direct_factor.log).

## 1. What is reused

\(A,X,Y\subseteq G\) have \(k\) elements each. Conditions (i) and (T)
are as in the cyclic note. (T) forces \(X\cap Y=\varnothing\). With
\(W=X\cup Y\) and \(f=r_{W-W}-r_{X-X}\), three facts from that note
are proved there for an arbitrary finite abelian group.

- Its inequality (3): \(f(0)=k\), and \(0\le f(g)\le3\) for \(g\ne0\).
- The tiling identity: \(\widehat f(\chi)=0\) at every nontrivial
  character with \(\widehat A(\chi)\ne0\).
- **Lemma 1:** if \(A\) is Sidon and \(\chi\) has order \(n>1\) and
  kernel of size \(D=N/n\), then \(k>D\,2^{\omega(n)-1}\) implies
  \(\widehat A(\chi)\ne0\).

Its proof uses only the surjection \(t:G\to\mathbb Z/n\mathbb Z\) with
fibres of size \(D\). Part 2 of the checker tests Lemma 1 exactly in ten
noncyclic groups (Section 5). Only its Lemma 2 assumed a cyclic group.

## 2. The shift lemma in any finite abelian group

**Lemma 2′.** Let \(G\) be a finite abelian group and \(P\) a nonempty
set of primes. For each \(p\in P\) let \(s_p\in G\) have order \(p\).
Suppose \(\widehat A(\chi)\ne0\) for every character \(\chi\) with
\(\chi(s_p)\ne1\) for all \(p\in P\). Then (i) and (T) imply
\(k\le3\cdot2^{|P|-1}\).

**Proof.** For a nonempty \(T\subseteq P\) put
\(\sigma_T=\sum_{p\in T}s_p\). Then \(\sigma_T\ne0\). Pick \(p\in T\)
and let \(m=\prod_{q\in T\setminus\{p\}}q\). Then
\(m\sigma_T=ms_p\), which is nonzero because \(p\nmid m\).

Let \(\tau_sf(g)=f(g+s)\). Since \(\tau_s\chi=\chi(s)\chi\), the
operator \(\Delta=\prod_{p\in P}(1-\tau_{s_p})\) multiplies the
coefficient of \(\chi\) in \(f\) by \(\prod_p(1-\chi(s_p))\). This
product vanishes unless \(\chi(s_p)\ne1\) for every \(p\). Such a
\(\chi\) is nontrivial, and so is its conjugate. By hypothesis
\(\widehat A\) does not vanish at either. The tiling identity then
kills the coefficient of \(\chi\). Hence \(\Delta f\equiv0\).
Evaluate at zero:
\[
 \sum_{T\subseteq P}(-1)^{|T|}f(\sigma_T)=0 .
\]
Move the odd subsets to the right. By (3) and \(\sigma_T\ne0\), the
left side is at least \(f(0)=k\). The right side is at most
\(3\cdot2^{|P|-1}\), since half of the \(2^{|P|}\) subsets are odd. ∎

With \(G=\mathbb Z/N\mathbb Z\) and \(s_p=N/p\), this is the accepted
Lemma 2.

## 3. Which characters survive: an order and kernel criterion

**Lemma 3.** Let \(C\le G\) be a cyclic direct factor of order \(p^e\)
and let \(s\in C\) have order \(p\). For a character \(\chi\),
\(\chi(s)\ne1\) exactly when \(\chi|_C\) has order \(p^e\).

Choose such factors \(C_p\) of orders \(p^{e_p}\) and elements
\(s_p\in C_p\) for \(p\in P\). The characters with \(\chi(s_p)\ne1\)
for all \(p\in P\) have exactly the orders
\[
 M=\{\,n\mid\exp G:\ p^{e_p}\mid n\ \text{for all }p\in P\,\},
\]
and every \(n\in M\) occurs. Their kernels have \(N/n\) elements. The
largest Lemma 1 threshold over \(M\) is attained at
\(n_0=\prod_{p\in P}p^{e_p}\):
\[
 \max_{n\in M}\frac Nn\,2^{\omega(n)-1}=\frac{N\,2^{|P|-1}}{n_0}.
 \tag{6}
\]

**Proof.** Let \(g\) generate \(C\). Then \(s\) is a multiple of
\(p^{e-1}g\) by a unit, and \(\chi(p^{e-1}g)=\chi(g)^{p^{e-1}}\). This
differs from \(1\) exactly when \(\chi(g)\) has order \(p^e\).

The orders of the surviving characters are divisible by every
\(p^{e_p}\) and divide \(\exp G\), so they lie in \(M\). Conversely,
let \(n\in M\). Write \(G=\bigoplus_{p\in P}C_p\oplus G'\). Take a
faithful character on each \(C_p\). Then choose \(\psi\) on \(G'\)
of order \(n'\), the product of the prime powers \(q^{v_q(n)}\) over
the primes \(q\) with \(q\notin P\) or \(v_q(n)>e_q\). Such a \(\psi\)
exists because each such \(q^{v_q(n)}\) divides \(\exp G'\). For
\(q\notin P\) this holds because the whole \(q\)-component lies in
\(G'\). For \(q\in P\) with \(v_q(n)>e_q\), the \(q\)-component has a
cyclic factor of order at least \(q^{v_q(n)}\), and it is not \(C_q\).
The product character survives and has order \(n\).

A character of order \(n\) maps \(G\) onto the \(n\)-th roots of unity,
so its kernel has \(N/n\) elements. For (6), write \(n=n_0m\) and let
\(\omega'(m)\) count the primes of \(m\) outside \(P\). Then
\(\omega(n)=|P|+\omega'(m)\) and \(m\ge2^{\omega'(m)}\). So the
threshold at \(n\) is the threshold at \(n_0\) times
\(2^{\omega'(m)}/m\le1\). ∎

**Proof of the theorem.** By the structure theorem, the \(p\)-primary
component of \(G\) has a cyclic direct factor of order \(p^{E_p}\),
and it is a direct factor of \(G\). Use these factors in Lemma 3. By
(6) and the second inequality of (5), every surviving character has
Lemma 1 threshold at most \(3k^2\,2^{|P|-1}/\prod_P p^{E_p}<k\). Lemma 1
therefore gives \(\widehat A(\chi)\ne0\) for all of them. Lemma 2′
gives \(k\le3\cdot2^{|P|-1}\), contradicting the first inequality of
(5). ∎

**Proof of the corollary.** Here \(N=3p^{2a}\), the primes are \(3\)
and \(p\), and \(E_3=1\). For \(P=\{p\}\), (5) reads
\(p^a>3\) and \(p^{e-a}>3\). Both hold when \(p\ge5\) and \(e>a\).
Conversely, let \(e\le a\). Then \(\{p\}\) fails, and \(\{3\}\) needs
\(3>3k\). \(\{3,p\}\) needs \(3p^e>6p^a\), which is false. For
\(k=2^a\), \(P=\{2\}\) needs \(2^a>3\) and \(2^{e-a}>3\). \(P=\{2,3\}\)
needs \(2^a>6\) and \(2^{e-a}>2\), and \(\{3\}\) fails. For \(k=3^a\)
the only prime is \(3\), so \(P=\{3\}\) and (5) reads \(3^a>3\) and
\(3^{E_3}>3^{a+1}\). ∎

**The cyclic case.** In \(\mathbb Z/3k^2\mathbb Z\) the exponents are
those of \(3k^2\). With \(P\) the primes of \(k\), (5) becomes the
condition of the cyclic note's first step. With \(P=\{3\}\) at \(k=6\)
it gives \(27>18\). The checker confirms that (5) applies to
\(\mathbb Z/3k^2\mathbb Z\) for every \(4\le k<400\). For \(k=2,3\) the
cyclic note uses separate arguments.

## 4. Scope: exact tilings, admissible systems, integers

(T) is an exact tiling: every element of \(G\) occurs exactly once among
\(x-a,\ a-x,\ y-a\). Every equation that conditions (ii)–(iv) of the
three-type Lemma 1 forbid would put one element into two of these
lists, as follows.

- \(x-y=a-a'\) gives \(x-a=y-a'\).
- \(x+x'=a+a'\) gives \(x-a=a'-x'\).
- \(x+y=a+a'\) gives \(y-a=a'-x\).

So an exact tiling satisfying (i) is an admissible triple that covers
all \(3k^2\) elements. [Lemma 1 (i)–(iv)](NOTES.md#2-exact-conditions)

Admissibility alone is much weaker, since admissible systems may miss
residues. In \(\mathbb Z/48\mathbb Z\) the best balanced triple covers
41 of 48. The enumerations of t-b6dc463e80 and t-fa0a662339 count
admissible triples of every coverage. The second shows that the largest
balanced admissible size in each group of order 75 is four. This note
says nothing about admissible systems with missing residues, nothing about near-tilings, and nothing about
integer systems. [Order 75](ORDER_75.md) · [Orders 12, 27, 48](ABELIAN_SMALL.md)

The integer three-type constant, the 34 block partitions and
t-6e4b61e654 remain open.

Because exact tilings are admissible, the accepted enumerations also
exclude exact tilings with (i) in every group they classify. At
orders 12 and 27 every balanced admissible triple misses some element,
and \(C_3^3\) has no balanced triples. At order 48 the
noncyclic groups have no balanced triples, and in \(C_3\times C_5^2\)
there are no \((5,5,5)\) triples. The table marks these groups as
*enumeration*.

## 5. Coverage for \(k\le30\) and at \(k=25\)

Part 3 of the checker lists all abelian groups of order \(3k^2\) for
\(2\le k\le30\), 214 groups in total. It tests (5) for every \(P\),
using the largest cyclic factor at each prime. The groups fall into
four classes.

- 29 are cyclic (accepted theorem).
- 45 are noncyclic and covered by (5).
- 8 are noncyclic and covered by the accepted enumerations at
  \(k\le5\).
- 132 remain open.

The log lists the open groups by invariant factors for every \(k\).

| \(k\) | Groups | Cyclic | Noncyclic, by (5) | Enumeration | Open |
|---:|---:|---:|---:|---:|---:|
| 2–5 | 12 | 4 | 0 | 8 | 0 |
| 6 | 6 | 1 | 1 (\(2,54\)) | 0 | 4 |
| 7 | 2 | 1 | 0 | 0 | 1 (\(7,21\)) |
| 10 | 4 | 1 | 1 (\(2,150\)) | 0 | 2 |
| 12 | 15 | 1 | 4 | 0 | 10 |
| 24 | 33 | 1 | 9 | 0 | 23 |
| 25 | 5 | 1 | 1 | 0 | 3 |
| 30 | 12 | 1 | 4 | 0 | 7 |

At \(k=10\) the covered group is \(C_2^2\times C_3\times C_{25}\), using
\(P=\{3,5\}\): \(75>60\) and \(10>6\). The 3-factor helps even when
\(3\nmid k\).

The full list at \(k=25\), \(N=1875\):

| Group | Exponent | Status | Sets \(P\) satisfying (5) |
|---|---:|---|---|
| \(C_3\times C_{625}\) | 1875 | cyclic (accepted) | \(\{5\},\{3,5\}\) |
| \(C_3\times C_{125}\times C_5\) | 375 | **excluded by (5)** | \(\{5\},\{3,5\}\) |
| \(C_3\times C_{25}\times C_{25}\) | 75 | open | none |
| \(C_3\times C_{25}\times C_5\times C_5\) | 75 | open | none |
| \(C_3\times C_5^4\) | 15 | open | none |

For the open groups at \(k=25\), the survivors of \(P=\{5\}\) include
characters of order \(25\), with threshold \(75\cdot1=75\ge25\). For
\(P=\{3,5\}\) they include order \(75\), with threshold \(25\cdot2=50\ge25\).
Lemma 1 does not apply to these characters, so Lemma 2′ cannot be
used. A different argument is needed, for example the
layer-counting route proposed for exponent \(p\) in t-b8e3815200.

## 6. Exact checks

The checker uses only integer arithmetic and the Python standard library.
Its random functions use a fixed seed, so the log is deterministic.

1. **Explicit characters.** It covers all 42 abelian groups of order
   \(3k^2\) with \(k\le10\), each a product of primary cyclic factors.
   A character \(c\) acts by \(\chi_c(g)=\zeta_L^{\sum_j c_jg_jL/m_j}\),
   where \(L=\exp G\). For each group, nonempty prime set \(P\) and
   choice of cyclic factor at each prime (245 cases), it does five things.
   - It computes the orders of the characters with \(\chi(s_p)\ne1\)
     directly and compares them with \(M\).
   - It checks every kernel size \(N/n\) by counting, over 6,450
     characters.
   - It checks (6).
   - It checks that all nonempty subset sums \(\sigma_T\) are nonzero.
   - It checks \(\Delta\) twice. Applied to a random integer sum of
     functions, each invariant under one \(s_p\), it gives zero. At
     zero it equals the signed subset expansion for a random integer
     function.
2. **Lemma 1 in noncyclic groups.** It enumerates all Sidon sets
   containing zero in ten noncyclic groups of orders 8 to 27. It tests
   \(\widehat A(\chi)=0\) exactly by dividing
   \(\sum_a z^{t(a)}\) by the cyclotomic polynomial \(\Phi_n\). It
   compares the result with the integer Ramanujan-sum identity
   \(\sum_{(u,n)=1}|\widehat A(\chi^u)|^2=\sum_{a,b}c_n(t(a-b))\),
   which is zero exactly at a zero, and with inequality (2). Every zero
   satisfies \(k\le D\,2^{\omega(n)-1}\). Some zeros lie on the
   boundary \(k=D\,2^{\omega(n)-1}\): 48 in \(C_3^2\), 480 in
   \(C_5^2\) and 108 in \(C_3\times C_9\). So the lemma's inequality
   cannot be relaxed to \(\ge\) in noncyclic groups either.
3. **Coverage.** It produces the table of Section 5 and the \(k=25\)
   list. It checks that, for \(k=p^a\) with \(5\le p\le997\),
   \(p^a\le10^6\) and \(1\le e\le2a\) (1,314 cases), (5) applies
   exactly when \(e>a\). It checks the stated conditions for
   \(k=2^a,3^a\) with \(a\le15\).

Run from the repository root:

~~~sh
python3 -ISB experiments/erdos530/upper-block-34/three-type/direct_factor.py > /tmp/direct_factor.log
diff -u experiments/erdos530/upper-block-34/three-type/direct_factor.log /tmp/direct_factor.log
scripts/check.sh
~~~

The run takes about 8 seconds. No Lean is involved.
