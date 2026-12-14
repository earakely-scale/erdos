# A first graph reduction for \(B_3\) sets

Write \(I_M=\{0,\ldots,M-1\}\), \(m=M^{1/3}\), and \(s_3(A)\) for the largest size of a subset of \(A\) whose unordered triple sums are distinct, including repeated summands. Erdős #241 concerns \(s_3(I_M)\). The analogue of #530 is \(\ell_3(N)=\min_{|A|=N,\ A\subset\mathbb R}s_3(A)\). Taking \(A=I_N\) gives the upper coefficient \(W=(2/0.574636066)^{1/3}=1.51546428\ldots\) for \(\ell_3\), using Green's argument and White's estimate as quoted in Formal Conjectures. [Pinned #241 statement and bounds](https://github.com/google-deepmind/formal-conjectures/blob/d0fda09/FormalConjectures/ErdosProblems/241.lean) · [Accepted method-transfer survey, §1](../../erdos530/method-transfer/NOTES.md)

For every \(B_3\) target of size \(\gg m\), signed differences of a small seed give a graph on \(O(m\log^4 M)\) sites, with \(\exp(o(m))\) possible descriptions (§1). On the lifts of a cyclic \(B_3\) set, a union of cliques gives the true maximum to within the number of layers minus one (§2). The general case has a concrete obstruction. Even the graph testing *every* pair for compatibility with a seed of size \(o(m)\) can miss at least \((1/162-o(1))M\) distinct signed values with genuine six-point collisions (§3).

The coefficients below normalize by the cube root of the size of the thinned **interval**. The lifts use complete periods. The two conditional rows describe what a general block cover would give at two different packing constants.

| Scope | Coefficient at retention \(1/2\) | Limit of the coefficient as retention tends to zero |
|---|---:|---:|
| Bose–Chowla lifts, sharp over fixed layer counts | \(0.76438291\) | \(0.68662842\) |
| Prescribed subexponential family of cyclic \(B_3\) lifts, upper bound | \(0.96306212\) | \(0.86509760\) |
| Unrestricted \(\ell_3\), **conditional** on the elementary packing coefficient \(D^3=6\) in the cover of §4 | \(1.38897593\) | \(1.24768663\) |
| Unrestricted \(\ell_3\), **conditional** on the interval coefficient \(D=W\) in the same cover | \(1.15839500\) | \(1.04056084\) |

Entries are rounded upward. The general covering lemma is open. The arguments here are paper proofs with exact finite checks.

## 1. Two free points and a small seed

Let \(T\subset I_M\) be \(B_3\), \(t=|T|\ge2\), and put \(P=(T-T)\setminus\{0\}\). Join distinct \(x,y\in I_M\setminus T\) if \((x+P)\cap(y+P)\ne\varnothing\). This tests a triple-sum equality with one free point on each side. Indeed, \(x+a-b=y+c-d\) gives \(x+a+d=y+c+b\). The multisets differ because \(x,y\notin T\). Thus \(I\setminus T\) is independent whenever \(T\subset I\) and \(I\) is \(B_3\). This is the signed-pair version of the first difference graph for Sidon sets. [Accepted #530 outer covering, Theorem 2](../../erdos530/upper-slope/NOTES.md) · [Phal–Gemini, fingerprint and thinning method](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

**Multiplicity bound.** For a finite set \(D\) write \(r_D(d)=|\{(u,v)\in D^2:u-v=d\}|\). Then \(|P|=t(t-1)\), and for \(d\ne0\),
\[
                   r_{T+T}(d)\le t,\qquad r_P(d)\le4t.                 \tag{1}
\]
To see this, padding by a fixed seed point gives \(B_2\), so each pair sum determines its unordered pair and each nonzero difference determines its ordered pair. Also \(a+b-c\), with \(c\notin\{a,b\}\), determines \(c\) and the multiset \(\{a,b\}\). Equating two such values gives a triple-sum equality. After cancellation its formal multiset difference has a unique negative coordinate.

If \(d=x-y\in P\), a pair-sum difference \(a+b-c-e=d\) gives \(\{a,b,y\}=\{c,e,x\}\). Thus its two pairs are \(\{x,z\},\{y,z\}\), with exactly \(t\) choices of \(z\). If \(d\notin P\) and \(d\ne0\), the two pairs have disjoint supports. Given one positive summand \(a\), the signed value \(a-d=c+e-b\) determines the other three summands by the preceding uniqueness. There are at most \(t\) representations. Finally, each representation of \(d=(a-b)-(c-e)\) assigns the two positive and two negative summands of a pair-sum difference to their roles in at most four ways. This proves (1).

**Outer covering.** Every \(B_3\) set of size at least \(t=\lfloor m/(\log M)^2\rfloor\), for large \(M\), is contained in \(F\cup U\), with its part on \(U\) independent in the seed graph. There are \(\exp(o(m))\) such descriptions, \(|F|=o(m)\), and \(|U|=O(m\log^4 M)\).

Choose \(T\) of size \(t\) in the target. For any current \(U\subset I_M\setminus T\) of size \(u\), let \(e(U)\) count its graph edges and \(h=|P|\). The \(hu\) sums in \(U+P\) take fewer than \(3M\) values. Cauchy–Schwarz and (1) give
\[
  \frac{h^2u^2}{3M}\le\sum_z|\{(x,p)\in U\times P:x+p=z\}|^2
       =hu+2\sum_{x<y\in U}r_P(y-x)\le hu+8t e(U).                    \tag{2}
\]
While \(u\ge6M/h\), query a maximum-degree vertex, breaking ties by its integer value. If it is outside the target, remove it. Otherwise record it and remove it and all its neighbors. Equation (2) gives average degree at least \(\lambda u\), with \(\lambda=h^2/(24tM)\). Each positive answer therefore reduces the current size by a factor at most \(1-\lambda\). For large \(M\) our choice of \(t\) has \(0<\lambda<1\). There are at most \(1+\lambda^{-1}\log M=O((\log M)^7)\) positive answers.

The seed and the set of positive answers determine the process by replay. Together they form \(F\). Specifying each recorded integer uses at most \(\lceil\log_2 M\rceil\) bits, so the log count is \(O(m/\log M+(\log M)^8)=o(m)\). At termination \(u<6M/h=O(m\log^4 M)\). This proves the covering. The remaining logarithmic factor prevents a constant upper coefficient from the site count alone.

## 2. A graph with bounded error on modular fibres

Fix \(v\ge1\) and a cyclic \(B_3\) set \(B\subset\mathbb Z/v\mathbb Z\). Let \(C=\{x\in I_M:x\bmod v\in B\}\), \(L=\lceil M/v\rceil\), and \(H(A)\) be the number of these residue classes hit by \(A\subset I_M\). Then, for **every** realization \(A\),
\[
              H(A)\ \le\ s_3(A\cap C)\ \le\ H(A)+L-1.                 \tag{3}
\]
Choose one site per occupied fibre for the lower bound. Projecting a triple equality fixes its residue multiset and hence its chosen sites. For the upper bound, sort the sites of a \(B_3\) subset in each of its occupied fibres. Its positive consecutive gaps within fibres are all distinct, even across different fibres, because the subset is \(B_2\). Each gap belongs to \(\{v,2v,\ldots,(L-1)v\}\). Every site after the first in its fibre uses one such gap. This proves (3). The upper argument applies to arbitrary residue support. The cyclic \(B_3\) hypothesis supplies the lower bound. [Accepted \(B_h\) section and Bose–Chowla construction](../../erdos530/bh/NOTES.md) · [Section floor for thinned hosts, Proposition 3](../../erdos530/upper-hosts/NOTES.md)

Thus a graph with a clique on each fibre measures \(s_3\) up to \(L-1\) sites. In particular a graph edge may join two sites that can coexist in a \(B_3\) set. The total number of extra sites is what (3) controls. When \(M=Lv\) and each site is retained independently with probability \(q\), \(H\) is binomial with parameters \(b=|B|\) and \(p_L=1-(1-q)^L\). For fixed \(L\) and \(b\to\infty\), \(s_3(A\cap C)/b\to p_L\) in probability.

The signed-value uniqueness from §1 also holds modulo \(v\). There are \(b\binom b2\) choices of \(a+c-d\) with the positive pair unordered, repetitions allowed, and \(d\notin\{a,c\}\). Their values avoid \(B\) by \(B_2\). Consequently
\[
         b^3-b^2+2b\le2v,\qquad b\le(2v)^{1/3}+1.                    \tag{4}
\]
For Bose–Chowla, \(v=r^3-1,\ b=r\) at prime powers \(r\). With \(M=Lv\), the true maximum in this cylinder divided by \((qM)^{1/3}\) therefore converges to \(p_L/(qL)^{1/3}\). Taking the best fixed \(L\) gives exactly the survey's floor \(F_3(q)\) for this class. Equation (3) shows that optimizing over *all* lifts, including repeated residues, has the same coefficient as choosing sections. Equation (4) gives \(2^{1/3}F_3(q)\) as an upper bound for general prescribed cyclic templates in complete periods. The uniform version follows in §4.

## 3. Six-point collisions invisible to pair tests

Take \(r\to\infty\) through prime powers, \(v=r^3-1\), \(M=6v\), and Bose–Chowla labels \(B\) with representatives in \(I_v\). Split them as equally as possible into three groups \(R_2,R_3,R_5\). Over \(b\in R_j\) keep the pair \(\{b,b+jv\}\), forming a set \(U\) of \(2r\) sites. Take any seed \(T\subseteq B\) among the low representatives, with \(t=|T|=o(r)\).

Use the **full pair test** on \(U\setminus T\). Keep \(x\) when \(T\cup\{x\}\) is \(B_3\), and join \(x,y\) when \(T\cup\{x,y\}\) fails to be \(B_3\). All sites on fibres untouched by \(T\) survive and form an independent set. Indeed, different fibres give a section. If both sites are in the same fibre, reduction modulo \(v\) fixes all the singleton contributions and the number of terms in the doubled fibre. Its sum then determines the number of high sites counted with multiplicity. Either kind of pair also extends to a set of size at least \(r\) by choosing single representatives in the other fibres.

Nevertheless, for each untouched \(a\in R_2,\ b\in R_3,\ c\in R_5\), there is the collision
\[
          (a+2v)+(b+3v)+c=a+b+(c+5v).                                \tag{5}
\]
All six sites are necessary, even with \(T\) present and with repeated summands allowed. In any triple equality, reduction fixes the multiplicity of each label on both sides. For a label used on both levels let \(\nu_i\) be the difference between its high-site counts. We have \(\sum_i|\nu_i|\le3\) and \(\sum_i j_i\nu_i=0\), where \(j_i\) is its gap in units of \(v\). With a site missing, at most two labels can have nonzero coefficients. A relation on two positive gaps with coefficient norm at most three requires equal gaps or one twice the other. The gaps \(2,3,5\) have neither property. All coefficients vanish, giving identical multisets. This proves minimality and rules out a two-sum explanation for (5).

For example, \(\{1,11,18\}\) is \(B_3\) modulo \(26\). Its six lifts give \(53+89+18=1+11+148=160\). Deleting any one of the six leaves all triple sums distinct.

These conflicts persist after discarding any further \(e=o(r)\) sites. At least \((\lfloor r/3\rfloor-t-e)_+^3\) triples of fibres are untouched, where \(z_+=\max(z,0)\). Different triples give distinct sum residues by cyclic \(B_3\). They also give distinct **signed** residues \(a+b-c\) by §1, each with a second representation \((a+2v)+(b+3v)-(c+5v)\). Hence the excess \(\sum_z(\#\{x+y-w=z\}-1)_+\), using unordered positive pairs and \(w\notin\{x,y\}\) on the surviving sites, is at least \((1/162-o(1))M\). A single compatibility graph from a sublinear seed cannot guarantee \(o(M)\) excess on every independent set.

There is also an exact cost after thinning. For \(A\subset U\), let \(H\) count its occupied fibres and \(J\) count the gap types with at least one fully retained pair. Then
\[
                         s_3(A)=H+\min(2,J).                           \tag{6}
\]
Two doubled fibres of the same type repeat a positive difference. Doubling one of each of the three types gives (5). Conversely, after choosing one point in each hit fibre, one may double a fibre of each of any two available distinct types. The coefficient argument above proves \(B_3\) for the resulting set. At fixed retention \(q\), (6) gives \(\mathbb E s_3=(2q-q^2)r+O(1)\). The full pair test admits every retained site on the \(r-t\) untouched fibres, so its mean independence number exceeds the true mean by at least \(q^2r-2qt-2\). This loss is on the \(M^{1/3}\) scale. The fibre cliques in (3) avoid it by allowing a bounded number of missed sites.

## 4. A sufficient container lemma and its price

Here is one deterministic target for the missing general rank reduction. A *block system* is a collection of disjoint nonempty sets of sites in \(I_M\). Its graph has a clique on each block. A section uses at most one site per block, and all its sites belong to the system.

**Proposed block cover with coefficient \(D\).** For every fixed \(k>0\), there are \(\exp(o(m))\) block systems, chosen before thinning. Every \(B_3\) set of size at least \(km\) becomes a section of one system after at most \(o(m)\) deletions. Every system \(\mathcal B\) satisfies
\[
                     \sum_{B'\in\mathcal B}|B'|^{1/3}
                              \le (D+o(1))m .                          \tag{7}
\]
Both error bounds are uniform for fixed \(k\). A sufficient budget for (7) is \(b^2 n\le(D^3+o(1))M\) with \(b\) blocks and \(n\) sites in their union, by Hölder. In complete periods the fibres in §2 have \(n=Lb\). Equations (3)–(4) give (7) with \(D=2^{1/3}\) for any prescribed family of \(\exp(o(m))\) such cylinders with \(L=o(m)\) uniformly, for the targets contained in them. Bose–Chowla gives \(D=1\) for its cylinders.

There are two natural budgets for unrestricted targets. For a single integer \(B_3\) set of size \(b\), its \(b\binom b2\) reduced signed values lie in an interval of length less than \(3M\). Consequently \(b^3\le(6+o(1))M\). Singleton blocks for that one set satisfy (7) with \(D^3=6\), or with \(D=W\) by the interval theorem. The missing assertion is that a subexponential family can cover *all* the targets while preserving one of these budgets as the blocks grow.

**Consequence on paper.** If this cover holds with \(D\), then for every fixed \(0<q<1\),
\[
        \limsup_{N\to\infty}\frac{\ell_3(N)}{N^{1/3}}
                \le D F_3(q),\qquad
        F_3(q)=\max_{j\ge1}\frac{1-(1-q)^j}{(qj)^{1/3}}.             \tag{8}
\]
In one system the maximum size of a retained section is the number \(Y\) of hit blocks. Linearity and the definition of \(F_3(q)\) give
\[
              \mathbb E Y=\sum_{B'}p_{|B'|}
                   \le F_3(q)q^{1/3}\sum_{B'}|B'|^{1/3}.
\]
There are \(b\le(D+o(1))m\) independent block indicators. Hoeffding gives \(\Pr(Y>\mathbb E Y+\epsilon m)\le\exp(-2\epsilon^2m^2/b)\) for \(b>0\). A union bound covers the entire family with exponentially small failure probability. Fix \(k>Dq^{1/3}F_3(q)\) and choose \(\epsilon>0\) smaller than half the gap. Even after the allowed \(o(m)\) deletions are added back, a retained \(B_3\) set of size \(km\) is excluded on this event. For \(M=\lfloor N/q\rfloor\), \(N=\lfloor(M+1)q\rfloor\) is a binomial mode, of probability at least \(1/(M+1)\). Some good host has exactly \(N\) sites. Let \(k\) decrease to the threshold to obtain (8). The same probability estimate proves the restricted-family statement in §2.

At \(q=1/2\) the unique maximizing width is three. Compare the cubes at \(j=1,2,3,4\), and use \(2/j\le2/5\) for \(j\ge5\). Thus \(F_3(1/2)^3=343/768\). The cyclic upper coefficient cubed is \(343/384\). Any general cover with \(D^3<768W^3/343=7.79299173\ldots\) would beat the interval. In particular the elementary budget \(D^3=6\) would already give \((343/128)^{1/3}=1.38897592\ldots\). The sharper budget \(D=W\) would give \(W(343/768)^{1/3}=1.15839499\ldots\).

For the sparse limit, put \(\lambda=-\log(1-q)\). Then \(F_3(q)=(\lambda/q)^{1/3}\max_{j\ge1}g(\lambda j)\) for \(g(x)=(1-e^{-x})/x^{1/3}\). As the mesh tends to zero the grid maximum converges to the continuous maximum, and \(\lambda/q\to1\). The unique positive critical point satisfies \(e^x=1+3x\) by differentiation and strict convexity of the exponential. There \(g(x)^3=27x^2/(1+3x)^3\). Taking \(q\downarrow0\) **after** the large-\(M\) limit gives the right column of the table. The open step for the \(1.04056084\) coefficient is (7) and its uniform covering property for general integer \(B_3\) targets.

## Reproduce

From the repository root, with standard-library Python 3.10 or later, run

~~~sh
python3 -I -S -B experiments/erdos241/b3-containers/check.py
~~~

The checker imports the accepted Bose–Chowla constructor. It checks (1)–(2) by two collision counts, replays the graph queries, and computes actual \(B_3\) maxima for every retained subset of the finite fibre examples by enumerating integer triple sums. It tests (5) with each of its six sites removed, checks (6) for every mask, and encloses all displayed constants with rationals. For the sparse limit it traps the root between \(1.903813694\) and \(1.903813695\) using a degree-24 exponential series and a geometric tail. The last line is `ALL PASS`. [Exact checker](check.py) · [Accepted finite-field constructor](../../erdos530/bh/check.py)

The #530 sources available offline use compression, cyclic templates and representative selection. The October sidon-palomar report is the earliest proof in those sources of the lower coefficient \(2/(3\sqrt3)\), followed by Park's independent proof. The broader literature on \(B_3\) containers and priority for the lemmas here could not be checked offline. [Bailleul–Riblet, §2](https://arxiv.org/abs/2605.03181) · [October sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
