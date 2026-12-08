# Six-colour difference families for the eight-block host

Seven finite systems for \(04|15|2|3|6|7\) pass the transversal test above the \(3/4\) threshold. Four realize every nonzero cyclic within-type gap exactly once. Two ways of extending such examples have quantitative obstructions. In six slices of Ruzsa's cyclic Sidon construction, two crossed differences force enough deletions to give mean at most \((1.478708+o(1))\sqrt L\), below the required \(1.5\sqrt L\). This holds after independent translations of the slices and arbitrary thinning. Refining admissible finite systems by a common digit gives a separate upper bound of \((1.171431+o(1))\sqrt L\). The existence of unrestricted above-threshold systems at infinitely many widths remains open. The proofs are on paper and the finite certificates use exact integer arithmetic. [Conditional host, §3](../../upper-conditional/NOTES.md) · [Localized optimum and the three groupings](../last-case/NOTES.md) · [Transversal criterion, Proposition 1](../../upper-fibre-pairs/NOTES.md)

Write \(I_L=\{0,\ldots,L-1\}\) and \(M=8L\). A fibre with column \(x\in I_L\) and type \(P\) offers the sites \(x+bL\) for \(b\in P\). An admissible system consists of disjoint fibres and every choice of one site per fibre has distinct unordered pair sums, including doubles. Its mean \(\mu\) is the sum of the weights \(w_P=1-\prod_{b\in P}d_b\), where \(100d=(55,62,30,53,62,64,28,46)\). All type lists below use this order.

| Type | \(A=04\) | \(B=15\) | \(C=2\) | \(D=3\) | \(E=6\) | \(F=7\) |
|---|---:|---:|---:|---:|---:|---:|
| \(5000w_P\) | 3295 | 3016 | 3500 | 2350 | 3600 | 2700 |

The target \(\beta\sqrt M\), with \(\beta=3/(4\sqrt2)\), equals \(3\sqrt L/2\). The accepted localized relaxation has maximum \(\|w\|_2\sqrt L=\sqrt{57975781}\sqrt L/5000\), attained in direction \(w\). Its balanced direction also exceeds the target since \((\sum w_P)^2/6=340808521/150000000>9/4\). [Localized packing, Theorem 1](../last-case/NOTES.md)

## Finite constructions

**Proposition 1 (exact certificates).** Each row gives an admissible system above \(3\sqrt L/2\). The gap column counts the distinct residues \(x-y\bmod L\) with \(x\ne y\) in the same type. Each counted residue has exactly one ordered representation across all six types.

| \(L\) | Counts \(A,B,C,D,E,F\) | \(5000\mu\) | Cyclic gaps out of \(L-1\) | Transversals |
|---:|---|---:|---:|---:|
| 6 | 1,1,1,1,1,1 | 18461 | 0/5 | 4 |
| 13 | 1,1,3,1,3,1 | 32661 | 12/12 | 4 |
| 19 | 1,1,3,1,4,1 | 36261 | 18/18 | 4 |
| 24 | 2,2,2,2,2,2 | 36922 | 12/23 | 16 |
| 25 | 1,1,3,1,4,3 | 41661 | 24/24 | 4 |
| 29 | 1,1,3,1,5,2 | 42561 | 28/28 | 4 |
| 30 | 2,2,3,1,3,2 | 41672 | 18/29 | 16 |

For example, at \(L=29\) the column sets are \(\{18\},\{7\},\{1,7,15\},\{8\},\{3,5,12,15,16\},\{2,7\}\). The \(L=30\) row has \(\mu/\sqrt L=1.521646\ldots\), close to the relaxed coefficient \(1.5228\ldots\). The table gives lower bounds on the finite optima. [All seven column lists](witnesses.json)

*Verification.* Enumerate every transversal and check all unordered sums with repetition using the accepted four-column routine. Independently, a collision has physical sites \(a<b\le c<d\) with \(a+d=b+c\). It can occur in a transversal exactly when its distinct sites belong to distinct fibres. The verifier groups the same collision once by \(b-a=d-c\) and once by \(c-a=d-b\), including the midpoint case \(b=c\) in both groups. The search groups by \(a+d=b+c\) and forbids the supports of compatible collisions. A sequential counter enforces the requested minimum in each type. Deleting any surplus fibres preserves admissibility. On every candidate fibre at widths \(1,\ldots,5\), the three encodings produce the same \(18,183,657,1642,3280\) supports, respectively. The verifier checks the three encodings again on each witness, enumerates the cyclic gaps and compares \(4(5000\mu)^2\) to \(9L\cdot5000^2\). [Independent checks](verify.py) · [SAT search](search.py) · [Accepted transversal routine](../four-column/enumerate_systems.py)

## Six slices with an asymptotically perfect difference packing

Let \(p=6k+1\) be prime, \(L=kp\), \(g\) a primitive root modulo \(p\), \(h=g^6\), and \(H=\langle h\rangle\) of order \(k\). Identify a column modulo \(L\) with its residues in \(\mathbb Z/k\times\mathbb F_p\). Choose the six \(a_i\) in different cosets of \(H\) in \(\mathbb F_p^\times\), and allow arbitrary \(b_i\in\mathbb F_p\). Before taking any subsets, the column set of type \(i\) is the graph
\[
 T_i=\{(u,a_i h^u+b_i):u\in\mathbb Z/k\}.
 \tag{1}
\]
When making physical sites we always use the representative of a column in \(I_L\).

**Proposition 2.** These graphs include all permutations and independent column translations of the six residue slices of a Ruzsa set, as well as common invertible column dilations. They have \(k\) columns of each type. Their within-type directed differences cover exactly the residues \((r,z)\) with \(r\ne0,\ z\ne0\), each once. This leaves \(7k-1\) of the \(L-1\) nonzero residues missing. Their full weight is \(18461k/5000\), above \(3\sqrt L/2\) as soon as \(k\ge18\).

*Proof.* Write the cyclic Ruzsa set as \(s_j=j\bmod (p-1)\), \(s_j=g^j\bmod p\) in \(\mathbb Z/(6L)\). Its Sidon property follows since the exponent difference \(j-j'\) fixes the ratio \(g^j/g^{j'}\), and a nonzero difference \(g^j-g^{j'}\) then fixes both powers. For \(j=i+6u\), the column \((s_j-i)/6\bmod L\) has coordinates \(u,(g^i h^u-i)/6\). Translation by \((s,t)\) multiplies \(a_i\) by \(h^{-s}\) and adds \(t\) to \(b_i\). A common multiplication by a unit \(v\bmod L\) multiplies all coefficients in the field by \(v\) and replaces the generator \(h\) by \(h^{v^{-1}\bmod k}\). This proves the claimed scope. [Ruzsa, Theorem 4.4](https://doi.org/10.4064/aa-65-3-259-282) · [Park, cyclic graph proof](https://doi.org/10.5281/zenodo.24528338) · [Earlier two-slice construction](../three-type/NOTES.md)

At a nonzero exponent difference \(r\), the field differences within type \(i\) are \(a_i(h^r-1)H\), each element once. The six cosets partition \(\mathbb F_p^\times\). At \(r=0\) the two columns in any one type coincide. The uncovered nonzero residues number \((p-1)+(k-1)=7k-1\). The weight comparison after squaring is \(3308521 k > 56250000\). There are arbitrarily large primes of the required form. For example, a prime divisor of \(t^2+t+1\) for \(t\) divisible by 6 and by any given finite list of primes is odd, exceeds 3, and has \(t\) of order 3 modulo that prime. ∎

**Theorem 3.** Uniformly in all the choices (1), including the assignment to the six types, every admissible system obtained by taking arbitrary subsets of those graphs satisfies
\[
 \limsup_{p\to\infty}\frac{\mu}{\sqrt L}
 \ \le\ \frac{325987}{90000\sqrt6}
 =1.47870706\ldots .
 \tag{2}
\]
Here and below the limit runs through primes \(p\equiv1\bmod6\). In units of \(\sqrt M\) the upper coefficient is \(325987/(90000\sqrt{48})=0.52280189\ldots\), below \(\beta\). In particular, changing \(o(k)\) fibres beyond arbitrary thinning preserves the exclusion.

The proof counts actual equalities of integer differences after the residues have been lifted to \(I_L\). A modular coincidence can wrap in just one of its two records. Keeping track of both starts of the records accounts for these losses.

### Character-sum estimate used in the count

We use the classical multiplicative Weil bound in the following form. For a character \(\rho\) of order \(n>1\) on \(\mathbb F_p^\times\), distinct field elements \(c_i\), and integers \(e_i\), suppose some \(e_i\) is nonzero modulo \(n\). Then
\[
 \left|\sum_{z\notin\{c_1,\ldots,c_s\}}
       \rho\!\left(\prod_{i=1}^s(z-c_i)^{e_i}\right)\right|
 \le (s-1)\sqrt p+s .
 \tag{3}
\]
One can reduce the exponents modulo \(n\) and omit zero exponents before applying the polynomial version. Removing the omitted roots costs at most \(s\). Only \(s\le4\) is used here. [A. Weil, *On some exponential sums*](https://doi.org/10.1073/pnas.34.5.204)

We record the consequence needed for the integer lift. Write \(e_q(z)=\exp(2\pi iz/q)\). Extend multiplicative characters, including the trivial one, by zero at zero. For any two such characters \(\chi,\psi\), \(v,\lambda\ne0\) and any \(b\),
\[
 \left|\sum_{z\in\mathbb F_p}\chi(z)\psi(vz+b)e_p(\lambda z)\right|
 =O(p^{3/4})
 \tag{4}
\]
with an absolute constant. To prove this, combine characters at coincident roots. If only trivial factors remain, the geometric sum with at most two points removed has modulus at most two. Otherwise write the product \(F(z)\) as a constant times powers of one primitive character on one or two distinct linear factors, with at least one exponent nonzero modulo \(p-1\). Any additional excluded roots cost \(O(1)\). In the expansion of the squared modulus, group terms by \(t=z'-z\). Except for the at most four differences of roots, the roots of \(F(z+t)\) are disjoint from those of \(F(z)\). At least one nontrivial exponent survives in \(F(z+t)\overline{F(z)}\), so its complete sum is \(O(\sqrt p)\) by (3). The exceptional correlations are at most \(p\) each. Taking absolute values after grouping gives \(O(p^{3/2})\) for the square, which proves (4).

### Integer coincidences in three prescribed types

Take a paired type \(X\), a singleton \(Y\), and the singleton \(Z\) four physical blocks above \(Y\). The two choices in \(X\) are also four blocks apart. We will use \((X,Y,Z)=(B,C,E)\) and \((A,D,F)\). A common modular difference \(d\) has a record from \(Y-X\) starting at column \(s_1\in T_X\) and another from \(Z-X\) starting at \(s_2\in T_X\). Each record ends at the representative of \(s_i+d\) in \(I_L\).

**Lemma 4.** There are \((1/36+o(1))L\) common modular records, one pair of records per common residue. Of these, \((1/54+o(1))L\) have \(s_1\ne s_2\) and give equal differences of actual sites, using the lower option of the first \(X\) fibre and the upper option of the second. Both estimates are uniform in (1).

*Proof.* Let \(r\) be the exponent difference and \(u,v\) the two starting exponents. Put \(t=h^r,\ x=h^u,\ y=h^v\), and set
\[
 U=a_Yt-a_X,\qquad V=a_Zt-a_X,\qquad \gamma=b_Y-b_Z .
\]
Then the equality of modular differences is
\[
 V y=U x+\gamma,\qquad t,x,y\in H.                           \tag{5}
\]
Both \(U\) and \(V\) are nonzero on \(H\), since \(a_X,a_Y,a_Z\) lie in different cosets. For a given \(r\), the field difference is \(Ux+b_Y-b_X\), which determines \(x\) and then \(y\). This proves uniqueness.

Let \(\xi\) be a character of order six. The average of its six powers is the indicator of \(H\), with all powers zero at zero. If \(\gamma\ne0\), for each \(t\in H\) expand both indicators for \(x\) and \((Ux+\gamma)/V\). The constant term contributes \((p-2)/36\). Every other term has a nontrivial exponent at one of the two distinct roots, giving \(O(\sqrt p)\) by (3). If \(\gamma=0\), every \(x\in H\) works precisely when \(U/V\in H\). Expand the two indicators of \(t\in H\) and \(U/V\in H\), summing over the field. The roots \(0,a_X/a_Y,a_X/a_Z\) are distinct. For powers \(i,j\) the exponents there are \(i,j,-j\). Each nonconstant term again satisfies (3). Thus the number of good \(t\)'s is \(p/36+O(\sqrt p)\). In both cases the total number of records is \(kp/36+O(k\sqrt p)\).

We next show that the triples \((s_1/L,s_2/L,d/L)\) are equidistributed in the three-dimensional unit torus, with counting measure divided by \(L\) and limiting mass \(1/36\). This controls the integer representatives simultaneously. Take any fixed nonzero frequency \((j_1,j_2,j_3)\in\mathbb Z^3\). In CRT coordinates a phase \(e_L(jz)\) is \(e_k(jp^{-1}z_k)e_p(jk^{-1}z_p)\), with inverses in their respective fields or residue rings. We can take \(k>1\) in this limit. For fixed \(t\), the \(u,v\) phases are multiplicative characters of \(x,y\) on \(H\). Every such character extends to \(\mathbb F_p^\times\) by cyclicity. Expand the two subgroup indicators as before. Substituting (5), the sum over \(x\) has the form (4) up to factors of modulus one, with additive coefficient
\[
 \lambda=k^{-1}\big(a_Xj_1+a_Xj_2 U/V+j_3 U\big)\pmod p .
\]
Indeed the field coordinates of the triple are \(a_Xx+b_X,\ a_Xy+b_X,\ Ux+b_Y-b_X\). Multiplying \(\lambda\) by \(kV\) gives the polynomial \(a_X(j_1V+j_2U)+j_3UV\) in \(t\). For all sufficiently large \(p\) it is nonzero. Its quadratic coefficient detects \(j_3\). If \(j_3=0\), the linear polynomials \(U,V\) are linearly independent because \(a_Y\ne a_Z\) and their common constant term is nonzero. Thus at most two \(t\)'s are exceptional. Bounding them trivially gives a Fourier sum of size \(O(kp^{3/4}+p)=o(L)\). All bounds are uniform in the six slices. Trigonometric approximation, together with the zero-frequency count, gives the asserted convergence for every set with boundary of volume zero.

For fixed \(d/L=\delta\), an integer difference is \(d\) when its start is in \([0,1-\delta)\) in normalized coordinates and is \(d-L\) otherwise. Both records choose the same difference on a region of cross-sectional area \((1-\delta)^2+\delta^2\). Its boundary has volume zero and its total volume is \(2/3\). The two chosen physical block offsets agree, so the resulting integer site differences agree. A shared \(X\) fibre would have \(x=y\), giving \((U-V)x=-\gamma\). Since \(U-V=(a_Y-a_Z)t\ne0\), this costs at most \(k\) records. All other collisions use four distinct fibres in one transversal. The count is consequently \((2/3)(L/36)+o(L)\). ∎

*Proof of Theorem 3.* Write \(r_i\) for the number of deleted columns of type \(i\). Every physical collision of Lemma 4 must lose a fibre. A fixed \(Y\) or \(Z\) fibre occurs in at most \(k\) collisions, one per possible \(X\) partner, by uniqueness at each modular difference. A fixed \(X\) fibre occurs in at most \(2k\), counting both records. Since \(L/k=p=6k+1\),
\[
 r_Y+r_Z+2r_X\ \ge\ (1/9+o(1))k .
\]
The two triples of types are disjoint. In each, the least cost per unit on the left is \(w_X/2\). Together they force weight loss at least \(((w_A+w_B)/18+o(1))k=(6311/90000+o(1))k\). Subtraction from \(18461k/5000\) gives \((325987/90000+o(1))k\). Now \(L/k^2\to6\), proving (2). Each additional fibre contributes at most \(18/25\), which proves the assertion about \(o(k)\) changes. ∎

**Corollary (arbitrary subgroup index).** Bound (2) still holds if \(p=sk+1\) with any index \(s\ge1\), \(H\) the subgroup of order \(k\), \(h\) any generator of \(H\), and each type an arbitrary subset of one graph (1) with \(a_i\ne0\). Slopes may lie in the same coset. The limit here is over \(L=kp\to\infty\).

*Proof.* Two graphs with \(a_iH=a_jH\) are cyclic column translates, since horizontal and vertical translations in CRT coordinates can be chosen independently. Undo the translations of all selected subsets in one coset, putting them in one \(k\)-point graph. Any two resulting subsets intersect in at most two points. Indeed, on aligned common points the two original integer columns differ by \(\delta\) or \(\delta-L\) for one fixed \(0\le\delta<L\). Among three common points two would have the same displacement. Their within-type pairs would repeat a positive difference in a reference transversal. By the pairwise intersection bound, the sum of the selected sizes in a coset is at most \(k+2\binom62\). Its weight is at most this quantity times its largest type weight.

For \(s\le5\), the resulting coefficient is at most the sum of the largest \(s\) weights divided by \(\sqrt s\), up to \(o(1)\) since \(L\to\infty\) forces \(k\to\infty\). Each of these five bounds is at most \(16111/(5000\sqrt5)=1.4410116\ldots\). The same estimate applies when \(s=6\) and fewer than six cosets occur. When \(s\ge7\), all six graphs together have weight at most \(18461k/5000\), giving a coefficient at most \(18461/(5000\sqrt7)\). The remaining case is Theorem 3. ∎

### Exact checks on the algebraic construction

The checker uses both the physical columns and the CRT description. It verifies every covered within-type residue, forms the two difference records independently as integer differences, and recomputes the common and compatible records by (5). For the raw \(a_i=g^i/6,\ b_i=-i/6\) and for a permuted example with all \(b_i=0\), it checks primes \(7,13,109,307,601,1201,3001\). For \(p\ge109\) on this list the full weight exceeds the target, and the finite deletion bound obtained from the actual collisions is already below it. Here are two raw examples. [Exact constructions and counts](ruzsa.py)

| \(p\) | \(L\) | Missing nonzero within-type gaps | \(B,C,E\) common / physical | \(A,D,F\) common / physical |
|---:|---:|---:|---:|---:|
| 109 | 1962 | 125 | 50 / 31 | 49 / 27 |
| 3001 | 1500500 | 3499 | 41596 / 27565 | 42021 / 27370 |

For each triple with exact physical count \(J\), the finite weight loss is at least \(J\min(w_X/2,w_Y,w_Z)/k\). These checks also cover a small-width regime in which many modular coincidences use incompatible lifts.

## Refining a finite system by a common digit

Start with an admissible parent of width \(q\) having \(s\) fibres. A child at width \(L=qH\), \(H\ge2\), assigns each of its fibres to a parent fibre of the same type. For each parent, the columns assigned to it must belong to a translate of an \(H\)-term arithmetic progression with one positive step common to all the progressions. The columns lie in \(I_L\). This includes replacing a parent column \(c\) by any subset of \(Hc+I_H\), or, in the opposite digit order, by any subset of \(c+qI_H\). The result below allows arbitrary placements of the progressions and arbitrary choices of their subsets.

**Proposition 5.** Every admissible child of any of the seven witnesses in Proposition 1 has \(\mu<3\sqrt{qH}/2\) for **every** \(H\ge2\). For arbitrary admissible parents and \(qH\to\infty\), all such children satisfy
\[
 \limsup\frac{\mu}{\sqrt{qH}}\ \le\ \frac{\sqrt{2144141}}{1250}
 =1.17143085\ldots .
 \tag{6}
\]
If both \(q\) and \(H\) tend to infinity, the ratio tends to zero.

*Proof.* Let \(n_f\) be the number of children of parent fibre \(f\), and \(N=\sum_f n_f\). Fix one physical block for each group of children, forming a reference transversal. Within a group the nonzero positive differences are the common step times indices in \(\{1,\ldots,H-1\}\). Any repeat of an index among these pairs would repeat a positive difference in the reference transversal. Thus
\[
 \sum_f \binom{n_f}{2}\le H-1,\qquad
 \mu\le\mu_{\rm parent}+w_{\max}(H-1),\qquad
 N^2\le s(N+2H-2).
 \tag{7}
\]
The weight inequality uses \(\max(0,n_f-1)\le\binom{n_f}{2}\), and the last inequality is Cauchy–Schwarz.

For \(H=2,3\) the middle inequality of (7) is already strictly below the target in every listed row. For \(H\ge4\), the quadratic inequality gives
\[
 \frac{N}{\sqrt H}
 \le \frac{s}{2\sqrt H}+\sqrt{2s+(s^2/4-2s)/H}
 \le a+\sqrt b,\quad
 a=s/4,\quad b=2s+\max(0,s^2/4-2s)/4.
\]
For the seven listed \((q,s)\), \(w_{\max}(a+\sqrt b)<3\sqrt q/2\). The verifier checks this in rational arithmetic by testing \(D=9q/(4w_{\max}^2)-a^2-b>0\) and \(D^2>4a^2b\). Since \(\mu\le w_{\max}N\), this proves the finite assertion for all multipliers. [Exact comparisons](verify.py)

For (6) we use a pooled version of the usual sliding-window argument. Take the indices of the children within each of their \(H\)-term progressions and let \(c_{f,t}\) count the indices in \([t,t+u)\), for \(1-u\le t\le H-1\). Each index contributes to \(u\) windows. A positive gap \(d<u\) occurs in at most one group and pair, and contributes \(2(u-d)\) off the diagonal. Hence
\[
 \frac{u^2\sum_f n_f^2}{H+u-1}\le \sum_{f,t} c_{f,t}^2
 \le uN+u(u-1).
 \tag{8}
\]
The first inequality applies Cauchy–Schwarz separately in each group. In particular, when \(s\) is bounded, (7) gives \(N=O(\sqrt H)\) as \(H\to\infty\). Taking \(u=\lceil H^{3/4}\rceil\) in (8) gives \(\sum_f n_f^2\le (1+o(1))H\). [Phal and Gemini, sliding-window identities](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Earlier pooled window bound for column sets, Lemma 0](../three-type/NOTES.md)

If \(q\) is fixed and \(H\to\infty\), it follows that
\[
 \frac{\mu^2}{qH}\le (1+o(1))\frac{\sum_f w_{P_f}^2}{q}.
\]
At \(q=1,2\), exhaustive enumeration of the parent families gives respective maxima \(2144141/1562500,\ 2224281/2000000\) for the quotient on the right. The first is attained in this finite maximization by \(B,C,E\) at column 0. The verifier invokes the accepted exhaustive enumerator through the full domain of \(6q\) fibres. For \(q\ge3\), any reference transversal of the parent gives \(\binom{s}{2}\le8q-1\), which implies \(s\le5q/2\) since at \(s=5q/2\) the quadratic \(s(s-1)/2\) already exceeds \(8q-1\). The quotient is therefore at most \(5w_{\max}^2/2<2144141/1562500\).

If \(q\to\infty\) and \(H\) is fixed, apply (8) to the **parent** with its six type groups, each on \(I_q\). Its positive within-type gaps are again distinct in a reference transversal. Thus \(\mu_{\rm parent}\le(\|w\|_2+o(1))\sqrt q\). By (7), \(\limsup\mu/\sqrt{qH}\le\|w\|_2/\sqrt2\), whose square is also less than \(2144141/1562500\). Finally, if both scales grow, the same parent pair count gives \(s=O(\sqrt q)\). From (7), \(N\le s+\sqrt{2sH}\), so \(N/\sqrt{qH}\to0\). The three cases exhaust subsequences as \(qH\to\infty\). ∎

## An admissible infinite family

**Proposition 6.** For infinitely many \(L\) there are admissible systems using all six types with \(\mu/\sqrt L\to12611/10000=1.2611\).

*Proof.* Take primes \(p\equiv1\bmod4\), put \(v=p(p-1)=4L\), and let \(T\subset\mathbb Z/v\) be the \(n=p-1\) point Ruzsa set of Proposition 2's proof. Such primes are unbounded, since for even \(t\) divisible by any given finite list of primes, a prime divisor of \(t^2+1\) is outside the list and has \(t\) of order four. For a uniformly random translate, let \(X\) count its points in one of the quarters of \(I_v\). Then \(\mathbb E X=n/4\), and \(\mathbb E X(X-1)\le L(L-1)/v\) because a fixed ordered pair of distinct sites occurs in at most one translate. Hence \(\operatorname{Var}(X)\le5n/16\), using \(v-n^2=n\). Choose a translate minimizing the sum of the four squared deviations from \(n/4\). Each quarter count is \(n/4+O(\sqrt n)\).

For the first and second quarters use the fibres of types \(A\) and \(B\) at their residue columns. In the third quarter put one residue in \(C\) and all others in \(E\). In the fourth put one in \(D\) and the rest in \(F\). All six types occur for large \(p\). Every option of a fibre has the same residue modulo \(4L\), and distinct fibres have distinct residues from the translated cyclic Sidon set. An equality of physical sums therefore uses the same unordered pair in any transversal. The mean is \(n(w_A+w_B+w_E+w_F)/4+O(\sqrt n)\), and \(n/\sqrt L\to2\). This gives the stated constant. One can also put a fixed fraction \(0<\theta<1\) of the respective quarter counts into each of \(C,D\). All six counts then have positive limiting proportions, and the coefficient is \(1.2611-0.045\theta\). The checker constructs the systems and verifies their modular pair sums for four primes. ∎ [Translated cyclic sections](../../upper-hosts/NOTES.md) · [Exact construction](ruzsa.py)

## Reproduction and remaining question

From the repository root run

~~~sh
d=experiments/erdos530/upper-block-34/construction
python3 -IB "$d/verify.py"
python3 -IB "$d/ruzsa.py"
scripts/check.sh
~~~

The two verifiers use the Python standard library and the accepted four-column routines. To repeat the witness search with CaDiCaL, use the type counts in the table. In particular,

~~~sh
python3 -IB "$d/search.py" 13 1,1,3,1,3,1 --cyclic-gaps
python3 -IB "$d/search.py" 19 1,1,3,1,4,1 --cyclic-gaps
python3 -IB "$d/search.py" 24 2,2,2,2,2,2 --cyclic-gaps --pool 13
python3 -IB "$d/search.py" 25 1,1,3,1,4,3 --cyclic-gaps
python3 -IB "$d/search.py" 29 1,1,3,1,5,2 --cyclic-gaps
python3 -IB "$d/search.py" 30 2,2,3,1,3,2 --cyclic-gaps --pool 14
~~~

For width 6 the counts are all one and the full pool suffices. The smaller pools restrict the discovery search at widths 24 and 30. All seven certificates are checked directly in the full physical interval. The solver also permits omitting the cyclic-gap constraint to search with just the original transversal condition.

The cyclic Ruzsa graphs supply near-perfect modular packings with the balanced profile, and Lemma 4 identifies the integer four-site configurations that prevent their realization above threshold. The finite examples permit exact cyclic packings at other profiles. A construction giving the required fixed excess for infinitely many widths would have to survive the physical comparisons across all three groupings. A general obstruction would have to treat systems outside both families studied here. The unrestricted last partition and SIH\((3/4)\) remain open. Literature and priority beyond the supplied offline references could not be checked.
