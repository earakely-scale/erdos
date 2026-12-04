# The repaired stability statement fails at 3/4: base-3 digit seeds

**Status.** Everything here is a paper proof or an exact computation; nothing is Lean-checked.
No new bound on \(\ell(N)\) is proved. The results are:

* **Theorem 3′** (the repaired dichotomy, stated exactly in §1) is a correct *implication*, but
  its hypothesis is **false at \(c=3/4\)** (Theorem E, §3): more than \(\exp(m/3)\) seeds fail
  the cyclic-template alternative, the few-free-sites alternative and the projected-progression
  alternative, the last even without its width cap. They also escape every prescribed
  subexponential list of cyclic templates. At \(c=89/100\) the hypothesis is neither proved nor
  refuted (§6).
* The accepted exact witness at \(M=15960\) is one of these seeds. An exhaustive search over all
  periods and steps shows that it fails the projected-progression alternative; the accepted
  witness at \(M=3272\) satisfies it (§2, computed exactly).
* The new seeds live in a new class, **digit seeds**: sections of the map \(x\mapsto\lfloor x/3\rfloor\)
  over a dense integer Sidon set. The eight-block host excludes this class with exponentially
  small failure probability (Theorem F, §4).
* §5 puts all exclusions proved so far in one form (Theorem G, fibre systems) and states the
  repaired hypothesis with four classes (Theorem 3″). §6 says where the argument stops.

Sources: [the conditional theorem](../upper-structured-host/NOTES.md) (task t-fd787424a0,
commit 800ed59; **not accepted on main** when this was written, so links to it dangle),
[its counterexamples and Theorem B](../upper-structured-stability/NOTES.md) (accepted),
[the eight-block host](../upper-hosts/NOTES.md), [the interval cover](../upper-large-deficit/NOTES.md).

## Notation

\(I_M=\{0,\dots,M-1\}\), \(m=\sqrt M\), \(h=\sqrt{M/2}\), \(k=\lceil ch\rceil=\lceil\beta m\rceil\)
with \(\beta=c/\sqrt2\). Sidon means distinct sums of unordered pairs, doubles included. A *seed*
is a \(k\)-point integer Sidon set in \(I_M\). For reduction \(\pi_v\) modulo \(v\) and any set
\(T\) of residues, \(d_v(S,T)=|S|-|\pi_v(S)\cap T|\), and
\(R_S(x)=|\{(s,u,z)\in S^3:s+u-z=x\}|\). The host \(A_M\) deletes the sites of block
\(\lfloor 8x/M\rfloor\) independently with probabilities \((55,62,30,53,62,64,28,46)/100\).

## 1. Theorem 3′, stated exactly

Rows: \((c,a,\rho)=(89/100,\,19/20,\,1/100)\) or \((3/4,\,499/500,\,1/300)\), and
\(r_{89/100}=1/5\), \(r_{3/4}=1/6\). For a seed \(S\) consider:

1. **Cyclic template.** There are \(1\le v\le 2M\) and a cyclic Sidon \(T\subseteq\mathbb Z/v\)
   with \(|T|\ge a\sqrt v\) and \(d_v(S,T)\le\rho m\).
2. **Few free sites.** Some integer progression \(P\subseteq I_M\) containing \(S\) has at most
   \(m/5\) points \(x\in P\setminus S\) with \(R_S(x)<M^{1/4}\).
3. **Projected progression.** There are \(M/2\le v\le 2M\), a map \(\phi(j)=u+dj\bmod v\)
   injective on \(I_L\), and an integer Sidon \(B_0\subseteq I_L\) with
   \(|B_0|\ge(1-\tau)\sqrt L\), \(\sqrt L\le H_0k\) and \(d_v(S,\phi(B_0))\le m/100\), for
   \((\tau,H_0)=(1/2000,\,101/100)\) or \((1/135,\,201/200)\).

**Theorem 3′ (conditional; proved in the two source notes).** Fix a row. If for every
sufficiently large even \(M\) all seeds except at most \(\exp(r_cm)\) satisfy 1, 2 or 3, then for
every large \(n\) some \(n\)-point subset of \(I_{2n}\) has no Sidon subset of size
\(c\sqrt n\); in particular \(\ell(n)<c\sqrt n\).

This is the statement at the end of Theorem B of the accepted counterexample note: the host
excludes classes 1 and 2 by Theorems 2 and 3 of the source, class 3 by Theorem B, and the
residual seeds by a first-moment count. The exclusion of class 1 depends on Theorem 2 of the
source, which is not yet accepted. **(3∞)** below denotes alternative 3 with the cap
\(\sqrt L\le H_0k\) removed, any \(1\le v\le2M\), and any \(\tau\le1/300\).

## 2. The two accepted witnesses against alternative 3 (computed exactly)

| \(c\) | \(M\) | \(k\) | edits \(\lfloor m/100\rfloor\) | window cap \(\lfloor(101k/100)^2\rfloor\) | pairs \((v,e)\) passing the window test | with integer Sidon indices | alternative 3 |
|---:|---:|---:|---:|---:|---:|---:|:--|
| \(89/100\) | 3272 | 36 | 0 | 1322 | 2058 | 1 | **holds**: \(v=2663\), \(d=1\), \(L=1246\), \(B_0\) = the 36 indices |
| \(3/4\) | 15960 | 67 | 1 | 4579 | 2508 | 0 | **fails** in both rows |

*What is searched.* If alternative 3 holds, at least \(k-\lfloor m/100\rfloor\) sites have distinct
residues \(u+dj\) with all \(j\) in a window of at most \(\lfloor(101k/100)^2\rfloor\) consecutive
integers (the larger cap), and these \(j\), lying in \(B_0\), form an integer Sidon set. If
\(g=\gcd(d,v)>1\) these sites are congruent modulo \(g\), and \(v/g\ge L\ge\binom{k-\text{edits}}2+1\)
bounds \(g\); no \(g\ge2\) in that range has a class with enough sites (both witnesses). Otherwise
\(j=e(x-u)\bmod v\) with \(e=d^{-1}\), and \(e\), \(v-e\) give mirror images. The script tries every
\(M/2\le v\le2M\) and every \(1\le e\le v/2\), keeps the pairs for which all but the allowed number
of sites fit in one window, and tests whether the indices in such a window are Sidon after the
allowed removals. For \(M=3272\) the single survivor is the natural period \(w=2663=2\cdot1332-1\)
of the paired lifts; with \(B_0\) the 36 indices, \(36^2\ge(1-\tau)^2\cdot1246\) and
\(1246\le(201\cdot36/200)^2\), so both rows of alternative 3 hold, as the family in Theorem A
of the accepted note must. For \(M=15960\) nothing survives.
[search_alt3.py](search_alt3.py) · [its output](search_alt3.log)

The accepted checker already certifies that the \(M=15960\) witness fails alternatives 1 and 2
(row \(3/4\)). **So this single accepted seed fails all three alternatives of Theorem 3′.** It is
not a paired lift: its sites are \(3r+\epsilon_r\) with \(\epsilon_r\in\{0,1\}\) and the 67 labels
\(r\in[0,5255]\) form an integer Sidon set ([check.py](check.py) verifies this from the
coordinates). §3 shows that this is a family.

## 3. Theorem E: digit seeds fail every alternative at \(c=3/4\)

**Theorem E.** Let \(c=3/4\). For every sufficiently large even \(M\) there are more than
\(\exp(m/3)\) seeds \(S\subseteq I_M\) with all of the following properties.

* (E1) For every \(1\le v\le2M\) and every cyclic Sidon \(T\subseteq\mathbb Z/v\) with
  \(|T|\ge(19/20)\sqrt v\): \(d_v(S,T)>m/8\).
* (E2) Every progression \(P\subseteq I_M\) containing \(S\) has at least \(k-2>m/5\) points
  \(x\in P\setminus S\) with \(R_S(x)=0\).
* (E3) Alternative 3 fails in both rows, and (3∞) fails as well.
* (E4) For any family of \(\exp(o(m))\) cyclic Sidon sets (any periods \(v\le 2M\), any sizes)
  fixed in advance, \(d_v(S,T)>k/3\) for every member \(T\).

Since \(\exp(m/3)>\exp(m/6)\), the hypothesis of Theorem 3′ is false at \(c=3/4\), as is the
weakening of the source that allows a prescribed list of templates with \(m/225\) edits.

**Construction.** Let \(p\) be the least prime with \(p\ge k+1\); \(p/k\to1\). The Ruzsa set gives an
integer Sidon set \(R\subseteq I_{L_0}\), \(L_0=p(p-1)\), with \(p-1\) elements (take residues
modulo \(L_0\) as integers). Fix any \(k\)-subset \(B\subseteq R\). Since \(3\beta^2=27/32<1\),
\(3L_0\le M\) for large \(M\). For \(\epsilon\in\{0,1\}^B\) put
\[
 S_\epsilon=\{3r+\epsilon_r:r\in B\}\subseteq I_{3L_0}\subseteq I_M .
\]
A sum \(3(r+r')+\epsilon_r+\epsilon_{r'}\) has \(\epsilon_r+\epsilon_{r'}\le2\), so it determines
\(r+r'\), hence \(\{r,r'\}\), hence the pair of sites. Thus each \(S_\epsilon\) is a seed, and the
\(2^k\) seeds are distinct. Call \(r\) the *label* of the two *options* \(3r,3r+1\). Choose
\(\epsilon\) uniformly; the \(k\) coordinates are independent fair coins. All probabilities below
are over \(\epsilon\) only.

**(E2).** Let \(x'=3r+1-\epsilon_r\) be the unused option of a label. A representation
\(x'=s_1+s_2-z\) reads \(3(r_1+r_2)+\epsilon_1+\epsilon_2=3(r+r_z)+(1-\epsilon_r)+\epsilon_z\). Both
digit sums are at most 2, so \(r_1+r_2=r+r_z\) and \(\{r_1,r_2\}=\{r,r_z\}\); then the digit sums
\(\epsilon_r+\epsilon_z\) and \(1-\epsilon_r+\epsilon_z\) differ. So \(R_S(x')=0\). A progression
of step at least 2 contains at most one option of each label, so it contains \(S_\epsilon\) with
probability at most \(2^{-k}\); there are \(O(M^3)\) progressions. Outside an event of probability
\(O(M^32^{-k})\) every progression containing \(S_\epsilon\) is an interval, which contains every
unused option strictly between \(\min S\) and \(\max S\): all but at most two.

**Distinct option residues.** Let \(v>k^2/4\). If options of two different labels agree modulo
\(v\), then \(3(r-r')=jv+\delta\) with \(\delta\in\{-1,0,1\}\) and \(|j|\le M/v<4/\beta^2<15\). Each
of these \(29\cdot3=87\) values of \(r-r'\) is nonzero and, \(B\) being Sidon, comes from at most
one ordered pair. Deleting one label from each pair leaves a set \(B^*\) of at least \(k-87\) labels
whose \(2|B^*|\) options are distinct modulo \(v\).

**(E1).** If \(v\le k^2/4\), then \(|T|\le\sqrt v+1\le k/2+1\) and \(d_v(S,T)\ge k/2-1\). Let
\(v>k^2/4\). By the cyclic covering theorem at density \(19/20\) (proved in the paragraph "All other
periods" of the accepted note), there are \(\exp(O(v^{7/16}\log v))\) containers \(C\subseteq\mathbb
Z/v\), fixed before \(\epsilon\), covering every such \(T\), each with a cyclic Sidon \(D\subseteq C\),
\(|C\setminus D|\le(b+o(1))\sqrt v\), \(b=741/6440\). Fix \(v\) and \(C\). At most one label of
\(B^*\) has both options in \(D\), because both options differ by 1 and \(D\) has at most one
ordered pair with difference 1. Every other label of \(B^*\) with both options in \(C\) uses a
residue of \(C\setminus D\), and different labels use different residues. So at least
\(k-88-|C\setminus D|\) labels have at most one option in \(C\); each puts its site outside \(C\)
with probability at least \(1/2\), independently. The expected number of sites outside \(C\) is at
least \((\beta-b\sqrt2-o(1))m/2>0.183\,m\). By Hoeffding the probability of at most \(m/8\) such
sites is \(\exp(-\Omega(m))\), and there are \(O(M)\exp(o(m))\) pairs \((v,C)\). For \(T\subseteq
C\), \(d_v(S,T)\) is at least the number of sites outside \(C\).

**(E4)** is the same argument with \(T\) in place of \(D=C\): at most one label of \(B^*\) has
both options in \(T\), so the expected number of sites off \(T\) is at least \((k-88)/2\).

**(E3).** Let \(v,L,u,d,B_0\) be as in alternative 3 or (3∞); \(\phi\) injective on \(I_L\) forces
\(L\le v\). If \(v\le k^2/4\), then \(\binom{|B_0|}2\le L-1\) gives \(|B_0|\le\sqrt{2v}+1\le
k/\sqrt2+1\) and \(d_v\ge(1-1/\sqrt2)k-1>m/100\). Let \(v>k^2/4\). We may assume
\(|B_0|\ge k-m/100\), so \(L=\Omega(M)\). The interval cover (\(K=96\), valid for every
\(\tau\le1/100\)) gives, for each \(L\), \(\exp(o(m))\) containers \(C'\subseteq I_L\), fixed in
advance, such that every admissible \(B_0\) lies in some \(C'\) with \(|C'\setminus B_0|\le
97\tau\sqrt L\). Fix \((v,L,u,d,C')\); there are \(O(M^4)\exp(o(m))\) such tuples. Write
\(\Gamma=\phi(C')\).

*Both options in \(\phi(B_0)\).* If \(3r\equiv u+dj_1\) and \(3r+1\equiv u+dj_2\) with
\(j_1,j_2\in B_0\), then \(d(j_2-j_1)\equiv1\), so \(d\) is a unit and \(j_2-j_1\equiv d^{-1}\)
modulo \(v\). As \(|j_2-j_1|<L\le v\), the integer \(j_2-j_1\) takes at most two values, each
nonzero, each from at most one ordered pair of the Sidon set \(B_0\); and \(u+dj_1\) determines
the label in \(B^*\). So at most 2 labels of \(B^*\) have both options in \(\pi_v^{-1}\phi(B_0)\).
Any other label of \(B^*\) with both options over \(\Gamma\) uses a residue of
\(\phi(C'\setminus B_0)\), different labels using different residues.

Hence the number \(X\) of sites of \(S_\epsilon\) with residue in \(\Gamma\) has
\[
 \mathbb E X\le 87+2+|C'\setminus B_0|+\tfrac12\bigl(k-|C'\setminus B_0|\bigr)
          \le \tfrac k2+\tfrac{97}{2}\tau\sqrt L+89 .
\]
In the capped rows \(\sqrt L\le H_0k\): \(\mathbb EX/k\le 0.5245\) and \(0.8611\) (plus \(o(1)\)),
against the required \(1-(1/100)/\beta>0.9811\). For (3∞), \(\sqrt L\le\sqrt{2M}\) and
\(\tau\le1/300\): \(\mathbb EX\le0.4938\,m\) against \(k-m/100>0.5203\,m\). Hoeffding and the union
bound finish: outside an event of probability \(\exp(-\Omega(m))\), \(|\pi_v(S)\cap\phi(B_0)|\le
X<k-m/100\) for every admissible tuple.

**Counting.** All four properties hold for a fraction \(1-\exp(-\Omega(m))\) of the \(2^k\)
choices, and \(k\log2\ge\beta m\log 2>m/3\) because \(\log2>56/81\). ∎

The constants are checked with rational arithmetic in [check.py](check.py), which also verifies on
all 1024 digit seeds over the Ruzsa set for \(p=11\) that they are Sidon and that unused options
have no representation.

## 4. Theorem F: the host excludes the digit class

**Digit class \(\mathcal D(\tau,\rho)\).** A seed \(S\) belongs to it if there are integers
\(x_0\ge0\), \(q\ge3\), \(L\ge1\) with \(x_0+q(L-1)+1\le M-1\), and an integer Sidon
\(B_0\subseteq I_L\) with \(|B_0|\ge(1-\tau)\sqrt L\), such that
\[
 |S|-\bigl|\{r\in B_0:\ S\cap\{x_0+qr,\ x_0+qr+1\}\ne\emptyset\}\bigr|\le\rho m .
\]
Every seed of Theorem E is in \(\mathcal D(\tau,0)\) for large \(M\) (\(x_0=0\), \(q=3\),
\(L=L_0\), \(B_0=R\)).

**Theorem F.** Let \(c=3/4\). With probability \(1-\exp(-\Omega(m))\), the eight-block host
\(A_M\) contains no seed of \(\mathcal D(1/2000,\,1/20)\).

*Proof.* A member has \(|B_0|\ge k-m/20\), so \(L=\Omega(M)\), and \(L\le M/3\). There are
\(O(M^3)\) triples \((x_0,q,L)\). For each, take the \(\exp(o(m))\) containers \(C'\) of the
interval cover at \(\tau=1/2000\) in \(I_L\), each with one certifying Sidon set \(B'\subseteq C'\),
\(|B'|\ge(1-\tau)\sqrt L\), \(|C'\setminus B'|\le97\tau\sqrt L\). The fibres
\(F_r=\{x_0+qr,x_0+qr+1\}\), \(r\in C'\), are disjoint because \(q\ge3\). A fibre inside block \(i\)
is hit by \(A_M\) with probability \(1-d_i^2\); at most 7 fibres straddle two blocks. The labels
\(r\) with \(F_r\) in block \(i\) form an interval of at most \(M/(8q)+1\le M/24+1\) integers.
The weighted window count for the Sidon set \(B'\)
([Lemma 6 of the host note](../upper-hosts/NOTES.md)) gives
\[
 \sum_{r\in B'}\Pr(F_r\text{ hit})\le\sqrt{\tfrac M{24}\sum_i(1-d_i^2)^2}+o(m)
   =\bigl(\sqrt{4.40913106/24}+o(1)\bigr)m<0.42862\,m .
\]
Adding the at most \(97\tau\sqrt{M/3}<0.02801\,m\) fibres over \(C'\setminus B'\), the expected
number of hit fibres over \(C'\) is below \(0.4567\,m\). The hits are independent, there are
\(O(m)\) fibres, and the family is fixed before the host is drawn. By Hoeffding and the union
bound, with probability \(1-\exp(-\Omega(m))\) every container has fewer than \(0.48\,m\) hit
fibres. A seed of the class inside \(A_M\) would give \(k\le0.48\,m+m/20=0.53\,m<\beta m\). ∎

Larger bases only help: the second moment is divided by \(q\). The same proof with fibres
\(\{x_0+qr+\delta:0\le\delta\le(q-1)/2\}\) is void at this density, because \(qL\le M\) and
\(L\ge(1-o(1))(k-\rho m)^2\) force \(q\le4\).

## 5. One form for all exclusions, and the statement that is left

A *fibre system* is a family \(\mathfrak f\) of pairwise disjoint nonempty subsets of \(I_M\). Its
*mean* is \(\mu(\mathfrak f)=\sum_{F\in\mathfrak f}\bigl(1-\prod_{x\in F}d(x)\bigr)\), with \(d(x)\)
the deletion probability at \(x\). A set \(S\) is *\(\rho\)-carried* by \(\mathfrak f\) if
\(|S|-|\{F\in\mathfrak f:F\cap S\ne\emptyset\}|\le\rho m\).

**Theorem G (reduction).** Let \(c\in\{89/100,3/4\}\), \(\rho\ge0\), \(\mu_0+\rho<\beta\),
\(r<\beta\log(25/18)\) and \(C<\infty\). Suppose that for every sufficiently large even \(M\) there
is a family of \(\exp(o(m))\) fibre systems, each with at most \(Cm\) fibres and mean at most
\(\mu_0m\), such that all seeds except at most \(\exp(rm)\) are \(\rho\)-carried by a member. Then
\(\ell(n)<c\sqrt n\) for all large \(n\), with a host in \(I_{2n}\).

*Proof.* The number \(X\) of hit fibres of one system is a sum of at most \(Cm\) independent
indicators with mean at most \(\mu_0m\). A \(\rho\)-carried \(S\subseteq A_M\) has \(k\le X+\rho m\).
With \(\eta=(\beta-\mu_0-\rho)/2\), Hoeffding gives \(\Pr(X\ge(\mu_0+\eta)m)\le\exp(-2\eta^2m/C)\),
and the union over the family is \(\exp(-\Omega(m))\). A residual seed survives with probability
at most \((18/25)^k\), so the residual union is at most \(\exp((r-\beta\log(25/18))m)\). Passing to
exactly \(n\) retained sites in \(I_{2n}\) costs a polynomial factor, as in Theorem 3 of the
source. ∎

Theorem G is a restatement, not a new estimate; it shows what an inverse theorem has to deliver.
Every exclusion so far is an instance: residue fibres over the containers of dense cyclic templates
(Theorem 2 of the source), singletons over one-step containers on a progression (alternative 2),
residue fibres over projected interval containers (Theorem B), and digit fibres (Theorem F).

**Theorem 3″ (conditional).** Let \(c=3/4\). If for every sufficiently large even \(M\) all seeds
except at most \(\exp(m/6)\) satisfy alternative 1, 2 or 3 of §1 or lie in \(\mathcal D(1/2000,1/20)\),
then \(\ell(n)<(3/4)\sqrt n\) for large \(n\). *Proof:* Theorem 3′'s proof with Theorem F added to
the union bound. By Theorem E the fourth class cannot be dropped.

## 6. Where this stops

* **No inverse theorem.** Neither Theorem 3′ at \(c=89/100\) nor Theorem 3″ at \(c=3/4\) is proved,
  and I found no approach: both ask for the structure of Sidon sets at relative deficit
  \(1-c/\sqrt2\ge0.37\), while the container notes reach deficits up to \(2/25\) only.
* **\(c=89/100\).** Digit seeds have at most \(\sqrt{M/3}\) points, below \(\beta m=0.629\,m\), so
  Theorem E has no analogue there. I have no seed at \(89/100\) outside alternatives 1–3, and no
  proof that there is none.
* **Thinned paired lifts (not proved).** Take Theorem A's seeds but with the Ruzsa prime
  \(p\approx(1+\theta)k\) and a random \(k\)-subset of the Ruzsa set. Their natural period violates
  the cap \(\sqrt L\le H_0k\). At \(c=3/4\) and \(1.091<1+\theta<1.22\) a first-moment count
  (containers of at most \(1.0701k\) residues, each label present with probability \(1/(1+\theta)\))
  indicates that they fail alternative 3 as capped; they satisfy (3∞). At \(89/100\) the same
  count needs \(1+\theta>1.087\) while failing alternative 2 needs \(1+\theta<1.06\). I did not
  complete either case.
* **A class I tried and discarded.** The Erdős–Turán template
  \(\{x\bmod(2p-1),\ x^2\bmod p\}\) in \(\mathbb Z/p(2p-1)\) has density \(1/\sqrt2\), but it is not
  saturated: for \(p=67,101,151\) some residues outside it have no representation at all.
* **What a further counterexample must look like.** By Theorems F and G it has to avoid every
  two-option fibration over a dense Sidon set seen so far (lifts \(r,r+w\) and digits
  \(3r,3r+1\)). Two nested lifts are impossible above \(\beta=1/2\), since each costs a factor 2 in
  length.

## Checks

    python3 -B experiments/erdos530/upper-structured-stability2/check.py
    python3 -B experiments/erdos530/upper-structured-stability2/search_alt3.py   # numpy, about 5 minutes on 4 cores
    python3 -B experiments/erdos530/upper-structured-stability/check.py           # accepted: alternatives 1 and 2 for both witnesses
    scripts/check.sh

`check.py` (standard library) verifies the constants of Theorems E and F with rationals, the digit
structure of the \(M=15960\) witness, the explicit data for alternative 3 on the \(M=3272\) witness,
the small family, and that `search_alt3.log` says what §2 reports. Theorems E, F, G and 3″ are paper
proofs. Literature and priority were not checked (no network).
