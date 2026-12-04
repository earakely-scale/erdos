# The transversal test for the eight-block host: one-shift pair systems

**Status.** Everything here is a paper proof or an exact computation; nothing is Lean-checked.
**No new bound on \(\ell(N)\) is proved.** The results (task t-8ef315c0d6, parts (a)–(d)):

* **Proposition 1** (necessity, proved): a transversal-Sidon fibre system with \(O(m)\) fibres and
  mean at least \((\beta+\eta)m\) would put a Sidon set of more than \(\beta m\) points in the host
  with probability \(1-\exp(-\Omega(m))\).
* **Proposition 2** (rigidity, proved): fibres of a sum-preserving map defined on all of \(I_M\)
  are sections over a cyclic Sidon template, so their mean is at most \((0.52578+o(1))m\).
* **Lemma 3** (coincidences, proved, every shift \(e\)): for a pair system \(\{y,y+e\}\), \(y\in X\),
  the three sets \(\Delta,\Delta+e,\Delta-e\) (\(\Delta=X-X\)) pairwise meet in at most \(2n\) points.
  The task's claims are the special cases \(t>e\), \(t>2e\), with \(n-2\) in place of \(n\), \(2n\).
* **Theorem 4** (window inequality, proved, new): with \(a_z=|X\cap[z,z+u)|\),
  \(\sum_z(a_{z-e}+a_z+a_{z+e})^2\le3u^2+27nu\). **Theorem 5** turns it into a bound on the mean
  by any function \(W\) with \(W(y-e)+W(y)+W(y+e)\ge1-d(y)d(y+e)\).
* **Corollary 6** (proved): \(n\le(1+o(1))\sqrt{(M+e)/3}\) and \(n\le(1/\sqrt2+o(1))m\) for every
  \(e\); for \(e=o(M)\) the mean is at most \((0.42862+o(1))m\) for every pair system, not only
  the digit class.
* **Theorem 7** (proved, constants computed exactly): for **every** shift \(1\le e<M\) every pair
  system has mean at most \((0.52548+o(1))m<\beta m=0.53033\,m\). So no one-shift pair system
  passes the transversal test against the host; the search in (d) finds nothing, and this is a
  proof, not a sampled search.
* **Not covered** (§7): systems whose fibres use different shifts (the pairing of blocks with
  \(0.5467\,m\) from the task is of this kind), fibres of three or more points off a common
  progression, and the inverse question whether every near-maximal seed is carried by a system
  treated so far. Theorem 3″'s hypothesis stays open.

Two statements of the task are corrected: the first \(M\) with a four-fibre adjacent system is
\(17\), not \(20\) (§3), and the dense template modulo \(M/2\) has mean \(0.51873\,m\); \(0.52548\,m\)
is the upper bound at \(e=M/2\), and I do not know whether it is attained (§6).

Sources: [the eight-block host, Lemma 6 and Theorem 9](../upper-hosts/NOTES.md),
[Theorem A (lifts)](../upper-structured-stability/NOTES.md),
[Theorems E–G (digits, fibre systems)](../upper-structured-stability2/NOTES.md).

## Notation

\(I_M=\{0,\dots,M-1\}\), \(m=\sqrt M\), \(\beta=3/(4\sqrt2)\), \(k=\lceil\beta m\rceil\). Sidon means
distinct sums of unordered pairs, doubles included. The host \(A_M\) deletes \(x\in I_M\)
independently with probability \(d(x)=d_{\lfloor8x/M\rfloor}\),
\((d_0,\dots,d_7)=(55,62,30,53,62,64,28,46)/100\); the mean of the \(d_i\) is \(1/2\).

A *fibre system* is a family \(\mathfrak f\) of pairwise disjoint nonempty subsets of \(I_M\), with
*mean* \(\mu(\mathfrak f)=\sum_{F\in\mathfrak f}(1-\prod_{x\in F}d(x))\), the expected number of
fibres containing a retained site. A *transversal* takes one point from each fibre. The system is
*transversal-Sidon* if every transversal is a Sidon set. Then every set with at most one point in
each fibre is Sidon, being contained in a transversal.

A *pair system with shift \(e\ge1\)* is given by \(X\subseteq I_{M-e}\) with \(X\cap(X+e)=\emptyset\):
its fibres are \(\{y,y+e\}\), \(y\in X\), and it is required to be transversal-Sidon. We call \(y\) the
*lower* and \(y+e\) the *upper* option of the fibre \(y\). Write \(n=|X|\), \(\Delta=X-X\) (so
\(0\in\Delta=-\Delta\)), \(\Delta^+=\Delta\cap[1,\infty)\), and
\(\omega(y)=1-d(y)d(y+e)\) for \(0\le y<M-e\), so that \(\mu=\sum_{y\in X}\omega(y)\). Since \(X\) is
a transversal, \(X\) is Sidon: every nonzero \(t\in\Delta\) is \(x'-x\) for exactly one ordered pair,
and \(\binom n2\le M-1\), so \(n\le\sqrt{2M}+1\).

## 1. Necessity (a)

**Proposition 1.** Let \(\eta>0\), \(C<\infty\), and let \(\mathfrak f\) be a transversal-Sidon fibre
system in \(I_M\) with at most \(Cm\) fibres and \(\mu(\mathfrak f)\ge(\beta+\eta)m\). Then with
probability at least \(1-\exp(-\eta^2m/(2C))\) the host \(A_M\) contains a Sidon set with at least
\((\beta+\eta/2)m\) points. If moreover \(M\ge M_0(\eta)\), then with probability
\(1-\exp(-\Omega_{\eta,C}(m))\) it has \(N=|A_M|\le M/2+M^{3/4}\) sites and a Sidon subset larger than
\((3/4+\eta/2)\sqrt N\).

*Proof.* The fibres are disjoint, so the events "\(F\) contains a retained site" are independent,
with probabilities \(1-\prod_{x\in F}d(x)\). Their number \(Y\) is a sum of at most \(Cm\) independent
indicators with mean \(\mu(\mathfrak f)\). Hoeffding's inequality gives
\(\Pr(Y\le\mu-\eta m/2)\le\exp(-2(\eta m/2)^2/(Cm))\). Choosing one retained site in each hit fibre
gives a set with at most one point per fibre, hence a Sidon subset of \(A_M\) with \(Y\) points.
\(N\) is a sum of \(M\) independent indicators with mean \(M/2\), so \(\Pr(N>M/2+M^{3/4})\le
\exp(-2m)\); and \((\beta+\eta/2)m=(3/4+\eta/\sqrt2)\sqrt{M/2}>(3/4+\eta/2)\sqrt{M/2+M^{3/4}}\)
for large \(M\). ∎

So if such systems exist for infinitely many \(M\), then for those \(M\) the host contains a seed
(a \(k\)-point Sidon set) with probability tending to one, and no union bound over classes of seeds
can show the opposite: the route to \(\ell(n)<(3/4)\sqrt n\) through this host would be closed.
The test needs no covering by containers; it only needs one system.

## 2. Rigidity (b)

**Proposition 2.** Let \(M\ge3\), \(G\) an abelian group and \(\psi:I_M\to G\) such that
\(x+y=z+w\) implies \(\psi(x)+\psi(y)=\psi(z)+\psi(w)\) for all \(x,y,z,w\in I_M\). Then
\(\psi(x)=g_0+xg\) for some \(g_0,g\in G\). If \(T\subseteq G\) is a Sidon set, the nonempty sets
\(\psi^{-1}(t)\), \(t\in T\), form a transversal-Sidon fibre system, and it is the system of
sections over a cyclic Sidon template: there are \(v\ge1\) and a Sidon set \(T'\subseteq\mathbb Z/v\)
with fibres \(\{x\in I_M:x\bmod v=a\}\), \(a\in T'\). Its mean is at most
\((\sqrt{13822219/50000000}+o(1))m<0.52578\,m\), uniformly in \(\psi\) and \(T\).

*Proof.* For \(0\le x,y\le M-2\), \(x+(y+1)=(x+1)+y\), so \(\psi(x+1)-\psi(x)=\psi(y+1)-\psi(y)=:g\),
and \(\psi(x)=\psi(0)+xg\). Let \(S\) be a transversal of the system. \(\psi\) is injective on \(S\)
with image in \(T\); if \(s_1+s_2=s_3+s_4\) in \(S\), then
\(\psi(s_1)+\psi(s_2)=\psi(s_3)+\psi(s_4)\), so \(\{\psi(s_1),\psi(s_2)\}=\{\psi(s_3),\psi(s_4)\}\)
and \(\{s_1,s_2\}=\{s_3,s_4\}\). If \(g\) has finite order \(v\), then \(a\mapsto g_0+ag\) is an
injective map \(\mathbb Z/v\to G\) which preserves sums of pairs up to the constant \(2g_0\), so
\(T'=\{a:g_0+ag\in T\}\) is Sidon in \(\mathbb Z/v\), and \(\psi^{-1}(g_0+ag)\) is the residue class of
\(a\) in \(I_M\). If \(g\) has infinite order, \(\psi\) is injective, the fibres are the singletons of
the integer Sidon set \(\psi^{-1}(T)\), and this set is a cyclic Sidon set modulo \(v=2M\).

For the mean, write \(t=v/M\). In the notation of the host note, the fibre over a residue \(a\) is hit
with probability \(y_t(a/M)\). For \(1/4\le t\le1\), (2) of Lemma 6 applied to the representatives
of \(T'\) in \(I_v\) gives \(\mu\le\sqrt{M\,J(t)}+o(m)\), and \(2J(t)\le13822219/25000000\) (Theorem 9
and its table; maximum at \(t=3/4\)). For \(v\ge M\) the fibres are singletons of an integer Sidon
set in \(I_M\), and the same lemma gives \(\sqrt{MJ(1)}+o(m)\). For \(v<M/4\),
\(|T'|\le\sqrt v+1<m/2+1\). ∎

The hypothesis that \(\psi\) is defined on all of \(I_M\) cannot be dropped: on
\(U=\{x:x\bmod3\in\{0,1\}\}\) the map \(x\mapsto\lfloor x/3\rfloor\) preserves sums (digit sums are at
most 2) and is not affine, and its fibres over a Sidon set are the digit systems \(\{3r,3r+1\}\) of
Theorem E. Sections 3–6 treat all systems of this two-point, one-shift shape.

## 3. Coincidences (c)

**Lemma 3.** Let \(X\) define a pair system with shift \(e\), and \(n=|X|\). Then

1. \(\pm e\notin\Delta\);
2. \(|\Delta\cap(\Delta+e)|\le2n\): if \(t,t-e\in\Delta\), then \(t=a-b\) with \(a,b,a'\in X\) and
   \(a+a'=2b+e\);
3. \(|\Delta\cap(\Delta+2e)|\le2n\): if \(t,t-2e\in\Delta\), then \(X\) contains a pair
   \(\beta_0,\beta_0+2e\) (unique) and \(t=\beta_0+2e-b\) or \(t=a-\beta_0\) for some \(a,b\in X\);
4. at most \(\max(n-2,0)\) values \(d\in\Delta^+\) have \(d+e\in\Delta^+\), and at most
   \(\max(n-2,0)\) have \(d+2e\in\Delta^+\).

Consequently \(f(s)=1_\Delta(s)+1_\Delta(s-e)+1_\Delta(s+e)\) satisfies
\(\sum_s(f(s)-1)^+\le6n\), and for every interval \(I\subseteq\mathbb Z\)
\[
 |\Delta\cap I|+|\Delta\cap(I-e)|+|\Delta\cap(I+e)|\le|I|+6n .
\]

*Proof.* A set of options is contained in a transversal exactly when no two distinct members lie in
one fibre; then it is Sidon. Two distinct options in one fibre are \(b\) and \(b+e\) for some
\(b\in X\). An upper option is never in \(X\), because \(X\cap(X+e)=\emptyset\); this is 1.

*2.* Let \(t=a-b\) and \(t-e=c-d'\) with \(a,b,c,d'\in X\). Then \(a+d'=(b+e)+c\). The multisets
\(\{a,d'\}\) and \(\{b+e,c\}\) differ, because \(b+e\notin X\). So the points \(a,d',b+e,c\) are not
in a common transversal: \(b\in\{a,d',c\}\). If \(b=a\), then \(c-d'=-e\), against 1. If \(b=d'\),
then \(a=c+e\), against 1. So \(b=c\) and \(a+d'=2b+e\). As \(X\) is Sidon, for each \(b\) at most one
unordered pair \(\{a,d'\}\subseteq X\) has this sum, which gives at most two values \(a-b\).

*3.* Let \(t=a-b\) and \(t-2e=c-d'\). Then \(a+d'=(b+e)+(c+e)\), and again the multisets differ. So
\(b\in\{a,d'\}\) or \(c\in\{a,d'\}\) (if \(b=c\) the two upper options are the same point, which is
no obstruction). If \(b=a\): \(t=0\) and \(d'=c+2e\). If \(c=d'\): \(t=2e\) and \(a=b+2e\). If
\(b=d'\): \(a=c+2e\) and \(t=c+2e-b\). If \(c=a\): \(d'=b+2e\) and \(t=a-b\). In every case \(X\)
contains a pair at distance \(2e\); it is unique because \(X\) is Sidon. Call it
\((\beta_0,\beta_0+2e)\). The values of \(t\) are \(\beta_0+2e-b\) (\(b\in X\)) and \(a-\beta_0\)
(\(a\in X\)), where \(0\) and \(2e\) occur in both lists: at most \(2n\) values.

*4.* Put \(t=d+e>e\) in 2: \(a-b>e\) and \(a'-b=e-(a-b)<0\), so \(a'<b<a\) and \(b\) is neither the
least nor the greatest element of \(X\); \(b\) determines \(t\). Put \(t=d+2e>2e\) in 3: either
\(t=\beta_0+2e-b\) with \(b<\beta_0\), or \(t=a-\beta_0\) with \(a>\beta_0+2e\); the elements
\(\beta_0,\beta_0+2e\) are excluded, and each other element gives at most one value.

*Consequence.* \((f(s)-1)^+\) is at most the number of pairs among \(\Delta,\Delta+e,\Delta-e\)
containing \(s\). \(|\Delta\cap(\Delta-e)|=|\Delta\cap(\Delta+e)|\le2n\) and
\(|(\Delta+e)\cap(\Delta-e)|=|\Delta\cap(\Delta+2e)|\le2n\). Sum \(f\) over \(I\). ∎

This proves the task's claims (at most \(n\), respectively \(2n\), values) and the displayed count
for general \(e\), with \(O(n)=6n\).

**Exhaustive check (computed).** `check.py` lists all pair systems with shift \(1\), \(\min X=0\)
and \(\max X+1\le39\) (3756 systems), and all pair systems with every shift and span at most 22
(1283 systems); Lemma 3 holds on each. For adjacent pairs the largest \(n\) in \(I_M\) is

| \(M\) | 4–8 | 9–16 | 17–29 | 30–40 |
|---|---:|---:|---:|---:|
| largest \(n\) | 2 | 3 | 4 | 5 |
| most \(d\in\Delta^+\) with \(d+1\in\Delta^+\), over optimal systems | 0 | 0 | 0 | 0 |
| most \(d\in\Delta^+\) with \(d+2\in\Delta^+\), over optimal systems | 0 | 1 | 2 | 3 |

(first optimal systems: \(\{0,2\}\), \(\{0,2,7\}\), \(\{0,2,10,15\}\), \(\{0,2,10,23,28\}\)). The
second count equals \(n-2\), so part 4 is sharp. The task reports the first four-fibre system at
\(M=20\); it is at \(M=17\): all 16 transversals of \(\{0,2,10,15\}\) are Sidon, and no system with
four fibres fits in \(I_{16}\) (both checked by direct enumeration of subsets and transversals,
independently of the search).

## 4. The window inequality

**Theorem 4.** Let \(X\) define a pair system with shift \(e\), \(u\ge1\) an integer,
\(a_z=|X\cap[z,z+u)|\) for \(z\in\mathbb Z\), and \(b_z=a_{z-e}+a_z+a_{z+e}\). Then
\[
 \sum_{z\in\mathbb Z}b_z^2\le3u^2+27nu .
\]

*Proof.* Let \(\varphi(s)=\max(u-|s|,0)\); \(\sum_s\varphi(s)=u^2\). For \(c\in\mathbb Z\) the number
of \(z\) with \(x\in[z,z+u)\) and \(x'\in[z+c,z+c+u)\) is \(\varphi(x'-x-c)\), so
\[
 R(c):=\sum_za_za_{z+c}=\sum_{(x,x')\in X^2}\varphi(x'-x-c)=\sum_{t\in\Delta}\varphi(t-c)+(n-1)\varphi(c),
\]
because every nonzero \(t\in\Delta\) comes from one ordered pair and \(t=0\) from \(n\). Now
\(\sum_zb_z^2=\sum_{i,j\in\{-1,0,1\}}R((j-i)e)\), and
\[
 \sum_{i,j}\sum_{t\in\Delta}\varphi(t+ie-je)=\sum_j\sum_s\varphi(s-je)f(s)
 \le\sum_j\Bigl(u^2+u\sum_s(f(s)-1)^+\Bigr)\le3u^2+18nu
\]
by Lemma 3, with \(f\) as there (\(f(s)\) is the number of \(i\) with \(s-ie\in\Delta\)). The
remaining terms are at most \(9(n-1)u\). ∎

For \(e\ll u\) this says that the short differences of \(X\) have density at most \(1/3\). In
general it bounds the window counts of the \(3n\)-point multiset \((X-e)\uplus X\uplus(X+e)\) by
three times the bound \(u^2+nu\) for one Sidon set, where Cauchy–Schwarz alone gives nine times.

**Theorem 5 (bound by a certificate).** Let \(X\) define a pair system with shift \(e\) in \(I_M\).
Let \(W:\mathbb Z\to\mathbb R\) vanish outside \([-e,M)\), take at most \(B\) maximal constant runs
there, satisfy \(|W|\le1\), and
\[
 W(y-e)+W(y)+W(y+e)\ \ge\ \omega(y)=1-d(y)d(y+e)\qquad(0\le y<M-e).            \tag{1}
\]
Then, with \(u=\lceil M^{3/4}\rceil\),
\[
 \mu=\sum_{y\in X}\omega(y)\le\sqrt{3\sum_zW(z)^2}\,\sqrt{1+9n/u}+4(3B+4)(\sqrt{2u}+2)
   =\sqrt{3\sum_zW(z)^2}+O\bigl((1+B)M^{3/8}\bigr).
\]

*Proof.* Put \(T(z)=W(z-e)+W(z)+W(z+e)\). Counting as in Theorem 4,
\(\sum_zW(z)b_z=\sum_{x\in X}\sum_{z\in(x-u,x]}T(z)\). \(T\) has at most \(3B+3\) points where its
value changes. Call \(x\in X\) *good* if \(u\le x\) and \(T\) is constant on \((x-u,x]\); then the
inner sum is \(uT(x)\ge u\,\omega(x)\) by (1). A bad \(x\) lies in one of at most \(3B+4\) intervals of
length \(u\), each containing at most \(\sqrt{2u}+2\) points of the Sidon set \(X\); for it the inner
sum is at least \(-3u\), while \(\omega(x)\le1\). Hence
\(u\mu\le\sum_zW(z)b_z+4u(3B+4)(\sqrt{2u}+2)\). By Cauchy–Schwarz and Theorem 4,
\(\sum_zW(z)b_z\le\sqrt{\sum_zW(z)^2}\sqrt{3u^2+27nu}\). Finally \(n\le\sqrt{2M}+1\) and
\(\sum_zW^2\le M+e<2M\). ∎

## 5. Consequences for \(n\) and for small shifts

**Corollary 6.** Let \(X\) define a pair system with shift \(e\) in \(I_M\).

1. \(n\le\sqrt{(M+e)/3}+O(M^{3/8})\) and \(n\le\sqrt{M-e}+O(M^{3/8})\). Hence
   \(n\le(1/\sqrt2+o(1))m\) for every \(e\), and \(n\le(1/\sqrt3+o(1))m\) when \(e=o(M)\).
2. Let \(I_{M-e}\) be cut into at most \(B\) intervals (cells) with \(l_j\) sites and weights
   \(0\le w_j\le1\), and let \(k_j\) be the number of points of \(X\) in cell \(j\). Then
   \(\sum_jw_jk_j\le\sqrt{\sum_jl_jw_j^2/3}+O(\sqrt{e}+BM^{3/8}+B\sqrt{e})\).
3. If \(e=o(M)\), then \(\mu\le\bigl(\sqrt{4.40913106/24}+o(1)\bigr)m<0.42862\,m\).

*Proof.* 1. Theorem 5 with \(\omega\) replaced by \(1\) (the proof uses only (1)) and \(W=1/3\) on
\([-e,M)\) gives the first bound. The second is the Erdős–Turán bound for the Sidon set
\(X\subseteq I_{M-e}\) (Lemma 6 of the host note, one cell). The two bounds cross at \(e=M/2\), where
both are \(\sqrt{M/2}\).

2. Let \(w(z)\) be the weight of the cell of \(z\), and \(0\) outside \(I_{M-e}\). Take \(W=w/3\).
Then \(W(y-e)+W(y)+W(y+e)=w(y)\) unless \(y\) is within \(e\) of a cell boundary. Apply the proof of
Theorem 5 with \(\omega=w\), counting these \(y\in X\) (at most \(2(B+1)(\sqrt{2e}+2)\) of them) as
bad.

3. Take the cells on which the blocks of \(y\) and of \(y+e\) are constant (at most 16). Those where
the two blocks differ have \(O(e)\) sites in total; on the others \(w=1-d_i^2\). Apply 2:
\(\sum_jl_jw_j^2\le(M/8)\sum_i(1-d_i^2)^2+O(e)\), and \(\sum_i(1-d_i^2)^2=4.40913106\). ∎

Part 1 is sharp at both ends: the digit systems \(X=3B\), \(e=1\), have \(n\sim m/\sqrt3\), and a
Sidon set modulo \(M/2\) with \(e=M/2\) has \(n\sim m/\sqrt2\) (its transversals are Sidon because
they reduce injectively onto it). Part 3 is the constant of Theorem F, now for every pair system
with \(e=o(M)\): no cover by containers and no density hypothesis on the labels is used.

## 6. Every shift (d)

Scale by \(M\): \(\theta=e/M\in(0,1)\), blocks \([i/8,(i+1)/8)\), \(d(z)=d_{\lfloor8z\rfloor}\) on
\([0,1)\), \(\omega_\theta(y)=1-d(y)d(y+\theta)\) on \([0,1-\theta)\). Let
\[
 V(\theta)=\inf\Bigl\{3\int_{-\theta}^1W^2:\ W(y-\theta)+W(y)+W(y+\theta)\ge\omega_\theta(y)\
 \text{for }0\le y<1-\theta\Bigr\}
\]
over step functions \(W\) on \([-\theta,1)\).

**Lemma 7a (structure of \(V\)).** \(V\) is continuous and affine between consecutive points of
\(\{k/(8j):1\le k\le8,\ j\ge1\}\); for \(\theta\ge\theta_0\) only \(j\le\lceil1/\theta_0\rceil+1\)
occur. The infimum is attained by a step function with \(0\le W\le1\) and \(O(\theta_0^{-2})\) steps.
For \(\theta\ge1/2\), \(V(\theta)=\int_0^{1-\theta}\omega_\theta^2\), which is affine between
multiples of \(1/8\).

*Proof.* The constraints only couple the points of one *chain* \(y+j\theta\), \(-1\le j\le J\), where
\(y\in[0,\theta)\) and \(J=J(y)\) is the last index with \(y+J\theta<1\); the constrained levels are
\(0\le j\le J-1\). So the problem is a separate finite-dimensional strictly convex quadratic
programme for each \(y\) in the values \(W_j=W(y+j\theta)\): minimise \(\sum_{j=-1}^JW_j^2\) subject to
\(W_{j-1}+W_j+W_{j+1}\ge1-d_{i_j}d_{i_{j+1}}\), where \(i_j\) is the block of \(y+j\theta\). It depends
only on the *type* \((J;i_0,\dots,i_J)\) of \(y\); its minimiser exists, and clipping to \([0,1]\)
keeps feasibility and does not increase the cost. The type is constant on the intervals of
\([0,\theta)\) cut out by the points \(i/8-j\theta\) (\(1\le i\le8\), \(0\le j\le J\)). As \(\theta\)
varies these points and the ends \(0,\theta\) move linearly, and the lengths of the intervals are
affine as long as their order is the same; an order change needs \(i/8-j\theta=i'/8-j'\theta\),
\(i/8-j\theta=0\) or \(i/8-j\theta=\theta\), that is \(\theta=k/(8j'')\) with \(1\le k\le8\) and
\(1\le j''\le J+1\le\lceil1/\theta\rceil+1\). So between two consecutive such values
\(V(\theta)=\sum_\tau\lambda_\tau(\theta)v_\tau\) with fixed types \(\tau\), fixed optimal values
\(v_\tau\) and affine lengths \(\lambda_\tau\ge0\); at the ends some lengths vanish, which gives
continuity. For \(\theta\ge1/2\) a chain has one constrained level if \(y<1-\theta\) and none otherwise; the
optimum is \(W_{-1}=W_0=W_1=\omega_\theta(y)/3\), with value \(3\cdot3(\omega_\theta(y)/3)^2=\omega_\theta(y)^2\)
after the factor 3 of the definition; the block pairs change only at multiples of \(1/8\). ∎

**Lemma 7b (small shifts).** For \(\theta\le1/32\) let \(D(z)\) be the least value of \(d\) on
\([z-2\theta,z+2\theta]\cap[0,1)\), and \(W(z)=(1-D(z)^2)/3\) on \([-\theta,1)\). Then \(W\) is
feasible and
\[
 3\int W^2=\frac13\Bigl[\frac18\sum_i(1-d_i^2)^2
   +2\theta\sum_{i=0}^6\bigl((1-\min(d_i,d_{i+1})^2)^2-(1-\max(d_i,d_{i+1})^2)^2\bigr)
   +\theta(1-d_0^2)^2\Bigr],
\]
which is increasing in \(\theta\) and equals \(0.21718\ldots\) at \(\theta=1/40\).

*Proof.* For \(0\le y<1-\theta\) both \(y\) and \(y+\theta\) are within \(2\theta\) of each of
\(y-\theta,y,y+\theta\), so \(D\le\min(d(y),d(y+\theta))\) at these three points and each
\(W\ge\omega_\theta(y)/3\). Since \(4\theta\le1/8\), \(D(z)=d(z)\) except on the \(2\theta\)-neighbourhood
of each interior block boundary on the side of the larger deletion probability, where \(D\) is the
smaller one; on \([-\theta,0)\), \(D=d_0\). ∎

**Theorem 7.** For every \(\varepsilon>0\) there is \(M_0\) such that for all \(M\ge M_0\) and all
\(1\le e<M\), every pair system with shift \(e\) in \(I_M\) has
\[
 \mu\le\Bigl(\sqrt{V_*}+\varepsilon\Bigr)m,\qquad
 V_*=\frac18\sum_{i=0}^3(1-d_id_{i+4})^2=0.27612821,\quad\sqrt{V_*}<0.52548<\beta .
\]
In particular no pair system has \(\mu\ge\beta m\) once \(M\) is large, for any shift.

*Proof.* By Theorem 5 (with \(W(z)=W_\theta(z/M)\); the blocks of the host are exactly
\(\lfloor8z/M\rfloor\), so (1) holds at every integer, and \(\sum_zW(z)^2=M\int W_\theta^2+O(B)\)) it
suffices to show \(V(\theta)\le V_*\) for all \(\theta\), with certificates of boundedly many steps.

* \(\theta\le1/40\): Lemma 7b, value at most \(0.21719<V_*\), at most 17 steps.
* \(1/40\le\theta\le1/2\): by Lemma 7a, \(V\le\max V(\theta_i)\) over the 106 points
  \(\theta_i=k/(8j)\), \(j\le41\), in this range (with the two ends). For each, `check.py` builds a
  feasible \(W\) constant on the cells of the grid \(\operatorname{lcm}(8,\text{denominator})\) (a
  numerical optimiser, then exact rational rescaling to feasibility) and evaluates
  \(3\int W^2\) with rationals. All are below \(V_*\) except at \(\theta=1/2\), where the value is
  \(V_*\) exactly; the largest below \(1/2\) is \(0.51099^2\) at \(\theta=7/16\).
* \(\theta\ge1/2\): by Lemma 7a the maximum of \(\int_0^{1-\theta}\omega_\theta^2\) is at a multiple
  of \(1/8\); the values at \(4/8,\dots,7/8\) are \(0.52548^2,0.48035^2,0.39158^2,0.26410^2\).

The number of steps is bounded in each range (Lemma 7a with \(\theta_0=1/40\)), so the error term
of Theorem 5 is \(O(M^{3/8})\) uniformly in \(e\). ∎

**The search asked for in (d).** Grid: \(e=qM/64\), \(1\le q\le63\) (and \(M/128\), \(M/256\) with
`--fine`). Constraint: (1). `check.py` prints for each \(q\) the certified bound and the *free*
bound \(\sqrt{\sum_y\omega(y)^2/M}\) that Lemma 6 alone gives. The free bound exceeds \(\beta\) for
every \(q\le31\) (up to \(0.73862\) at \(q=1\)); the certified bound never does:

| \(q\) | 1 | 8 | 13 | 16 | 24 | 28 | 31 | 32 | 40 | 48 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| certified | 0.43581 | 0.46852 | 0.49331 | 0.46732 | 0.49491 | 0.51099 | 0.52190 | 0.52548 | 0.48035 | 0.39158 |
| free | 0.73862 | 0.71164 | 0.67656 | 0.65461 | 0.58843 | 0.55784 | 0.53375 | 0.52548 | 0.48035 | 0.39158 |

The maximum is \(0.52548\) at \(e=M/2\). Since the certificates are upper bounds for every density
profile of the labels, block-constant or not, there is nothing left to search in this class: no
\((e,\rho)\) reaches \(\beta m\).

**What is attained.** At \(e=M/2\) the bound on \(n\) is attained by a dense Sidon set modulo
\(M/2\). Such a set is equidistributed, so its mean is \((m/\sqrt2)\) times the average weight:
\(0.51873\,m\), not \(0.52548\,m\). The value \(0.52548\,m\) would need a pair system whose label
density is proportional to \(\omega\); I do not know whether one exists. Either way it is below
\(\beta m\), and below the bound \(0.52578\,m\) for cyclic templates.

**Finite sizes (computed).** The \(o(m)\) of Theorems 5 and 7 is of relative order \(M^{-1/8}\),
and small systems do exceed the limiting bounds: the template modulo \(M/2\) over the Ruzsa set for
\(p=101\) (\(M=20200\), 100 fibres, all transversals verified Sidon) has mean \(0.53362\,m>\beta m\),
because its hundred labels are split \(22,18,32,28\) over the four quarters instead of evenly. Along
\(p=211,1009,5003,30011,100003\) the means are \(0.52582,0.52007,0.51868,0.51834,0.51868\) times
\(m\), converging to \(0.51873\); the digit systems give \(0.41600,\dots,0.42262\), converging to
\(m^{-1}\cdot(m/\sqrt3)(1-\tfrac18\sum d_i^2)=0.42277\). Theorem 7 is a statement about large \(M\)
only, like every bound on this route.

## 7. How much of the gap this closes, and where it stops

* The task notes that pairing blocks freely, \((0,1),(3,4),(5,7)\) with singles \(2,6\), would give
  \(\sqrt{\sum l_jw_j^2}=0.5467\,m>\beta m\) if only Lemma 6 constrained the labels. That pairing uses
  the shifts \(M/8\) and \(M/4\) in different parts of the host. **Theorem 7 does not cover it**: it
  closes the gap for systems with one shift only (there, from the free bound \(0.73862\,m\) down to
  \(0.52548\,m\)). For a system with fibres \(\{y,y+e_y\}\) the proof of Lemma 3 gives relations
  \(a+d'=(b+e_b)+c\) with the same case analysis, but the count of coincidences now depends on how
  \(e_y\) varies, and I did not carry it out. A two-shift system with mean above \(\beta m\) is not
  excluded by anything here.
* Fibres with three or more points are covered only when they lie in a residue class
  (Proposition 2 and Theorem 9).
* Proposition 1 turns any such system into a failure of the host; none was found. All
  transversal-Sidon systems treated so far (cyclic templates: \(0.52578\); one-shift pairs:
  \(0.52548\)) stay below \(\beta=0.53033\), with margins \(0.0045\) and \(0.0048\).
* This is a statement about fibre systems, not about seeds: whether all but \(\exp(m/6)\) seeds are
  carried by such systems (the hypothesis of Theorem 3″) is untouched.
* Literature and priority were not checked (no network).

## Checks

    python3 -B experiments/erdos530/upper-fibre-pairs/check.py          # under a minute, standard library
    python3 -B experiments/erdos530/upper-fibre-pairs/check.py --fine   # also the grids M/128, M/256
    python3 -B experiments/erdos530/upper-hosts/check.py                # accepted: Theorem 9's table
    scripts/check.sh

`check.py` verifies with rationals: \(\beta\), \(13822219/50000000\) (recomputed through the
accepted `block_extrema`), \(4.40913106/24\), \(V_*\), the dense-template mean and the free pairing
value; the exhaustive tables of §3 with Lemma 3 and Theorem 4 on every system; Lemma 3 and
Theorem 4 on digit systems and on templates modulo \(M/2\) over Ruzsa sets (\(p=31,61,101\), all
transversals tested by an exact pairwise criterion, itself compared with brute force); the finite-size table of §6; the grid
table; the 106 breakpoints and the small-shift certificate of Theorem 7; and, as a numerical test of
Lemma 7a, that on the 12 intervals between consecutive breakpoints in \([1/5,7/8]\) the value at the
midpoint is the mean of the values at the ends (gap below \(10^{-9}\)). Propositions 1–2,
Lemma 3, Theorems 4–5, Corollary 6, Lemmas 7a–7b are paper proofs; Theorem 7 is a paper proof
whose finitely many constants are computed exactly.
