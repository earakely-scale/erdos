# The four-column constraint for block fibre systems, and the partition (04)|(15)|2|3|6|7

Step 2 of t-6e4b61e654 (task t-84fa06f652). Setting and notation are those of
[upper-fibre-dichotomy §3](../../upper-fibre-dichotomy/NOTES.md) and
[upper-conditional §3](../../upper-conditional/NOTES.md).

**Result in one paragraph.** The four-column identity is an exact bijection (Theorem 1). For a
transversal-Sidon family all its degenerate terms are explicit and of size $O(n)$ (Lemma 2,
Theorem 3). Its content beyond pair counting is that the *overlaps* of the difference sets of
two pairs of types are tied: the overlap of the classes $(P,Q),(R,S)$ equals the overlap of
$(P,R),(Q,S)$. For $(04)|(15)|2|3|6|7$ this constraint **does not exclude** the accepted constant profile
$(1,1,1,1,1,1)$, nor the near-optimal profile $(18,17,19,13,20,15)$ (relaxed objective
$1.52271$ against the numerical optimum $1.52284$ and the threshold $3/2$): for each, an
explicit packing law with rational weights meets every shift budget, is a joint packing of
all shift sets, and has crossing-symmetric overlap totals on all $6^4$ quadruples of types
(Proposition 4, exact certificates). So the worst partition is still undecided.

| Claim | Status |
|---|---|
| Theorem 1 (identity, pattern by pattern, all $j$) | proved on paper; checked by enumeration |
| Lemma 2 (what the Sidon property adds), Theorem 3 (explicit degenerate terms, bound $116n+70$) | proved on paper; checked by enumeration |
| Enumeration: 19,290 families, zero mismatches (see Reproduction for the list) | computation, exact integers |
| §3 necessity of (M1)–(M4) for a constant profile | on paper, as a proof sketch (a compactness argument; not needed for Proposition 4) |
| Proposition 4: the profiles $(1,\dots,1)$ and $(18,17,19,13,20,15)$ satisfy (M1)–(M4) | computation, exact rationals (`profile_certificate.py`) |
| Realizability of the profile by an actual system | **open**, not addressed |

No Lean is involved. I could not consult the literature beyond the offline references.

## 0. Setting

$M=8L$, a partition $\mathcal P$ of the block indices $0,\dots,7$. A fibre $f$ has a column
$x_f\in I_L$ and a type $P_f\in\mathcal P$; its options are the points $x_f+bL$, $b\in P_f$.
$\mathfrak F$ is a finite family of fibres. It is *admissible* if its fibres are pairwise
disjoint (as sets of options) and every transversal is an integer Sidon set, repeated summands
allowed: $p+q=p'+q'$ forces $\{p,q\}=\{p',q'\}$ as multisets. Subfamilies of admissible
families are admissible.

For sets of fibres $U,V,W_1,\dots,W_4\subseteq\mathfrak F$, $\delta\in\mathbb Z$ and
$j\in\mathbb Z$ put

$$ r_{UV}(\delta)=|\{(f,g)\in U\times V:\ x_f-x_g=\delta\}|,\qquad
 N_j(W_1,W_2,W_3,W_4)=|\{(f,g,h,k)\in W_1\times W_2\times W_3\times W_4:\ x_f-x_g-x_h+x_k=jL\}|. $$

Since columns lie in $I_L$, only $j\in\{-1,0,1\}$ occur. The *pattern* of a quadruple
$(f,g,h,k)$ is the partition of the positions $\{1,2,3,4\}$ into classes of equal fibres (15
patterns); $N_j^{\pi}$ counts the quadruples of pattern $\pi$. The pattern
$\{1\}\{2\}\{3\}\{4\}$ (four distinct fibres) is called non-degenerate, written
$N_j^{\rm nd}$. For a pattern $\pi$, $\pi'$ is its image under the transposition $(2\,3)$ of
positions.

For a window $[z,z+u)$ and a type $P$, $C_P(z)$ is the set of fibres of type $P$ with column in
the window, $a_P(z)=|C_P(z)|$, and $N^z_j(P,Q,R,S)=N_j(C_P(z),C_Q(z),C_R(z),C_S(z))$. If
$2u\le L+1$ then $|x_f-x_g-x_h+x_k|\le 2(u-1)<L$ inside a window, so only $j=0$ occurs there.

## 1. The identity

**Theorem 1 (four columns).** For every finite family of fibres (admissible or not), all
$W_1,\dots,W_4$, every $j$ and every pattern $\pi$,

$$ \sum_{\delta} r_{W_1W_2}(\delta)\,r_{W_3W_4}(\delta-jL)\;=\;N_j(W_1,W_2,W_3,W_4)\;=\;
 N_j(W_1,W_3,W_2,W_4)\;=\;\sum_{\delta} r_{W_1W_3}(\delta)\,r_{W_2W_4}(\delta-jL), \tag{1}$$

$$ N_j^{\pi}(W_1,W_2,W_3,W_4)=N_j^{\pi'}(W_1,W_3,W_2,W_4). \tag{2}$$

Also $N_j(W_1,W_2,W_3,W_4)=N_j(W_4,W_2,W_3,W_1)=N_{-j}(W_3,W_4,W_1,W_2)=N_{-j}(W_2,W_1,W_4,W_3)$.
In windows: $N^z_j(P,Q,R,S)=N^z_j(P,R,Q,S)$ for every $z$, and after summing over $z$ each
quadruple has the weight $(u-\operatorname{spread})_+$ on both sides, where the spread is the
largest minus the least of its four columns.

**Proof.** A quadruple with $x_f-x_g=\delta$ satisfies the equation iff $x_h-x_k=\delta-jL$;
grouping by $\delta$ gives the first equality, and the last is the same for the other
grouping. The map $(f,g,h,k)\mapsto(f,h,g,k)$ is a bijection
$W_1\times W_2\times W_3\times W_4\to W_1\times W_3\times W_2\times W_4$. It preserves
$x_f-x_g-x_h+x_k$ and the multiset of the four columns, and it carries the pattern $\pi$ to
$\pi'$. This gives the middle equality, (2) and the statement on window weights. The other
symmetries come from the bijections exchanging positions $1,4$ (the two plus signs), exchanging
the two pairs, and exchanging inside both pairs; the last two change the sign of the left side
of the equation. ∎

The same number is the count of $x_f+x_k=x_g+x_h+jL$, so the "sum" form gives nothing further.

## 2. What the Sidon property adds, and the degenerate terms

For types put $P-Q-R+S=\{a-b-c+d:\ a\in P,b\in Q,c\in R,d\in S\}$. Note
$0\in P-Q-R+S\iff(P-Q)\cap(R-S)\neq\varnothing\iff(P-R)\cap(Q-S)\neq\varnothing$: the conflict
relation between pairs of types is itself invariant under the crossing.

**Lemma 2.** Let $\mathfrak F$ be admissible with $n$ fibres, and let $C_P$ be its fibres of
type $P$, $a_P=|C_P|$.

1. $r_{C_PC_Q}(\delta)\le1$ for all $P,Q,\delta$, except that $r_{C_PC_P}(0)=a_P$ (the pairs
   $(f,f)$).
2. There are at most 14 ordered pairs $(g,k)$ of distinct fibres with $x_g=x_k$, in the whole
   family. Their types are disjoint.
3. If $f,g,h,k$ are four distinct fibres of types $P,Q,R,S$ with $x_f-x_g-x_h+x_k=jL$, then
   $-j\notin P-Q-R+S$. The condition is invariant under exchanging $Q,R$ and under
   exchanging $P,S$.
4. If $f,g,h$ are three distinct fibres of types $P,Q,R$ with $2x_f-x_g-x_h=jL$, then there is
   no $a\in P$, $b\in Q$, $c\in R$ with $2a-b-c=-j$. For fixed $f$ and $j$ there are at most 30
   ordered pairs $(g,h)$ of this kind.

**Proof.** Points of distinct fibres are distinct, because fibres are disjoint.

(3) Take $a-b-c+d=-j$. The points $p_f=x_f+aL$, $p_g=x_g+bL$, $p_h=x_h+cL$, $p_k=x_k+dL$ lie in
a common transversal and $p_f-p_g-p_h+p_k=jL+(a-b-c+d)L=0$. So $p_f+p_k=p_g+p_h$ with four
distinct points, against the Sidon property. The value $a-b-c+d$ is symmetric in $(b,c)$ and
in $(a,d)$.

(4) With $2a-b-c=-j$ the same computation gives $2p_f=p_g+p_h$ with $p_g\ne p_h$ in one
transversal. For the count fix a reference transversal $\rho$ ($\rho_g=x_g+b_gL$). Then
$\rho_g+\rho_h=2x_f-jL+(b_g+b_h)L$ with $0\le b_g+b_h\le14$, and a Sidon set has at most one
unordered pair with a given sum. That gives at most 15 unordered, 30 ordered pairs.

(2) If $x_g=x_k$ and $g\ne k$, then $\rho_g-\rho_k=cL$ with $1\le|c|\le7$ ($c\ne0$ by
disjointness). A Sidon set has at most one ordered pair with a given nonzero difference, so
there are at most 14 such ordered pairs. Two disjoint fibres in one column have disjoint types.

(1) Let $(f,g)\ne(h,k)$ in $C_P\times C_Q$ with $x_f-x_g=x_h-x_k=\delta$. Fix $a\in P$,
$b\in Q$, with $a=b$ when $P=Q$. If $f=h$ then $x_g=x_k$ with $g\ne k$ of the same type, so
both contain $x_g+bL$: impossible. Likewise $g=k$ is impossible. If $f=g$ (so $P=Q$,
$\delta=0$) then $x_h=x_k$, and $h\ne k$ is impossible as before, so $h=k$: these are the
diagonal pairs counted in $r_{C_PC_P}(0)$, and the same argument shows that no pair
$(f,g)$ with $f\ne g$ has $\delta=0$ when $P=Q$. So assume $f\ne g$, $h\ne k$, $f\ne h$,
$g\ne k$. If $f=k$ (so $P=Q$) then $g\ne h$, since $g=h$ would give $\delta=-\delta=0$. Now
$2(x_f+aL)=(x_g+aL)+(x_h+aL)$ for three distinct fibres in one transversal, against Sidon;
likewise for $g=h$. Otherwise the four fibres are distinct, $-0\in P-Q-P+Q$, and (3) with
$j=0$ applies. ∎

For an admissible family and types $P,Q,R,S$ put (all for the classes $C_P$ of one window, or
of the whole family)

$$ \sigma_{PQ}=|\{(g,k)\in C_P\times C_Q:\ g\ne k,\ x_g=x_k\}|,\qquad
 m_{P;QR}=|\{(f,g,h)\in C_P\times C_Q\times C_R\ \text{distinct}:\ 2x_f=x_g+x_h\}|. $$

By Lemma 2, $\sum_{P,Q}\sigma_{PQ}\le14$, $\sigma_{PQ}=0$ unless $P\cap Q=\varnothing$, and
$m_{P;QR}\le30a_P$. Write $[\,\cdot\,]$ for the indicator of a list of equalities.

**Theorem 3 (exact finite form at $j=0$).** For an admissible family, in any window (or for
the whole family), and for all types $P,Q,R,S$,

$$ N_0(P,Q,R,S)=N_0^{\rm nd}(P,Q,R,S)+[P{=}Q][R{=}S]\,a_Pa_R+[P{=}R][Q{=}S]\,a_Pa_Q-[P{=}Q{=}R{=}S]\,a_P+E(P,Q,R,S), \tag{3}$$

where the fourteen degenerate patterns contribute exactly

| pattern (equal fibres) | count |
|---|---|
| $f=g$, $h=k$, $f\ne h$ | $[P{=}Q][R{=}S]\,(a_Pa_R-[P{=}R]a_P)$ |
| $f=h$, $g=k$, $f\ne g$ | $[P{=}R][Q{=}S]\,(a_Pa_Q-[P{=}Q]a_P)$ |
| $f=g=h=k$ | $[P{=}Q{=}R{=}S]\,a_P$ |
| $f=k$, $g=h$, $f\ne g$ (one column) | $[P{=}S][Q{=}R]\,\sigma_{PQ}$ |
| $f=g$; $h\ne k$ in one column | $[P{=}Q]\,(a_P-[P{=}R]-[P{=}S])\,\sigma_{RS}$ |
| $h=k$; $f\ne g$ in one column | $[R{=}S]\,(a_R-[R{=}P]-[R{=}Q])\,\sigma_{PQ}$ |
| $f=h$; $g\ne k$ in one column | $[P{=}R]\,(a_P-[P{=}Q]-[P{=}S])\,\sigma_{QS}$ |
| $g=k$; $f\ne h$ in one column | $[Q{=}S]\,(a_Q-[Q{=}P]-[Q{=}R])\,\sigma_{PR}$ |
| $f=g=h\ne k$, $f=g=k\ne h$, $f=h=k\ne g$, $g=h=k\ne f$ | $[P{=}Q{=}R]\sigma_{PS}$, $[P{=}Q{=}S]\sigma_{PR}$, $[P{=}R{=}S]\sigma_{PQ}$, $[Q{=}R{=}S]\sigma_{QP}$ |
| $f=k$; $g\ne h$ (midpoint) | $[P{=}S]\,m_{P;QR}$ |
| $g=h$; $f\ne k$ (midpoint) | $[Q{=}R]\,m_{Q;PS}$ |

and $E$ is the sum of rows 4 to 11, so $0\le E\le116\,n+70$. Moreover
$N_0^{\rm nd}(P,Q,R,S)=0$ whenever $(P-Q)\cap(R-S)\ne\varnothing$, and in every case

$$ N_0^{\rm nd}(P,Q,R,S)=N_0^{\rm nd}(P,R,Q,S). \tag{4}$$

The same holds for $j=\pm1$ with $N_j^{\rm nd}(P,Q,R,S)=0$ whenever $-j\in P-Q-R+S$; there the
three first rows are absent, and the rows with a same-column pair would need two columns at
distance $L$, which is impossible in $I_L$. What remains is the non-degenerate term, the two
midpoint rows (with $2x_f=x_g+x_h+jL$), and row 4, which now counts the pairs with
$2(x_f-x_g)=jL$: at most one per ordered pair of types, by Lemma 2(1).

**Proof.** Each row is the direct count of its pattern: an equality of fibres forces the
equality of the types named in the bracket and reduces the equation $x_f-x_g=x_h-x_k$ to an
identity (rows 1–3), to an equality of two columns of distinct fibres (rows 4–9), or to a
midpoint relation (rows 10–11). In row 5, for instance, $f=g$ gives $x_h=x_k$ with $h\ne k$,
and $f$ ranges over $C_P$ minus those of $h,k$ that lie in it; a same-column pair has
different types, so at most one of $[P{=}R],[P{=}S]$ is 1 when $\sigma_{RS}\ne0$. The rows
exhaust the 14 degenerate patterns. The bound: row 4 and the four entries of row 9 are at
most 14 each, rows 5–8 at most $14n$ each, rows 10–11 at most $30n$ each. The vanishing is
Lemma 2(3), and (4) is (2) for the non-degenerate pattern, which is fixed by $(2\,3)$. ∎

**What is new in (4).** Let $D_{PQ}=\{x_f-x_g:(f,g)\in C_P\times C_Q,\ f\neq g\}$. By Lemma
2(1) each difference has one representation, so
$N_0^{\rm nd}(P,Q,R,S)=|D_{PQ}\cap D_{RS}|-O(n)$ for $(P,Q)\ne(R,S)$: it is the *overlap* of
two difference sets. Inequality (3) of the dichotomy note, and its joint form in step 1
(t-d63530767f), use only that conflicting classes do not overlap. Identity (4) says in
addition that the overlaps of non-conflicting classes are tied:
$|D_{PQ}\cap D_{RS}|=|D_{PR}\cap D_{QS}|+O(n)$. A packing of the shift sets can therefore not
choose its overlaps freely. This is a constraint on the joint packing, not on the window
counts $a(z)$ alone.

**Windows.** Summing (3) over $z$ with $n$ fibres in total: every fibre lies in $u$ windows, a
same-column pair in $u$ windows, so the degenerate part other than the three first rows is at
most $(116n+70)u$ in total, against main terms of order $u^2$ at the scale
$u=\lceil M^{3/4}\rceil$ of Theorem 3 of the dichotomy note, where $n=O(\sqrt M)$.

**A system checked by hand.** $L=3$, partition $(04)|(15)|2|3|6|7$, fibres
$f_1=(x{=}0,\{0,4\})$, $f_2=(x{=}1,\{2\})$, $f_3=(x{=}1,\{3\})$, $f_4=(x{=}2,\{7\})$: points
$\{0,12\},7,10,23$. Both transversals $\{0,7,10,23\}$ and $\{12,7,10,23\}$ are Sidon (pair
sums $7,10,23,17,30,33$ plus doubles $0,14,20,46$; and $19,22,35,17,30,33$ plus
$24,14,20,46$). The columns $0,1,1,2$ give $x_{f_1}-x_{f_2}=x_{f_3}-x_{f_4}=-1$: a
non-degenerate quadruple for $(P,Q,R,S)=(04,2,3,7)$, allowed because
$P-Q-R+S=\{0-2-3+7,\,4-2-3+7\}=\{2,6\}\not\ni0$. Crossed: $x_{f_1}-x_{f_3}=x_{f_2}-x_{f_4}=-1$,
the same quadruple read for $(04,3,2,7)$. So
$N^{\rm nd}_0(04,2,3,7)=N^{\rm nd}_0(04,3,2,7)=1$. The pair $(f_2,f_3)$ shares column 1
(types $2,3$ are disjoint), so $\sigma_{2,3}=\sigma_{3,2}=1$, and for $(P,Q,R,S)=(04,04,2,3)$
row 5 gives $a_{04}\sigma_{2,3}=1$: the quadruple $(f_1,f_1,f_2,f_3)$, whose crossed image
$(f_1,f_2,f_1,f_3)$ is row 7 for $(04,2,04,3)$.

## 3. The constant profile of (04)|(15)|2|3|6|7

Types $A=(04)$, $B=(15)$, $2,3,6,7$; $v=(1,1,1,1,1,1)$ is the accepted profile
([block-profiles.csv](../../upper-fibre-dichotomy/block-profiles.csv)). The budgets
$v^{\mathsf T}A_sv$, $s=0,\dots,7$, are $6,6,6,5,4,3,2,1$, so $\alpha=v/\sqrt6$ and
$(w^{\mathsf T}\alpha)^2=340808521/150000000>9/4$ (the relaxed mean is $1.5073/\sqrt8\cdot m$
against $1.5/\sqrt 8\cdot m$).

**What a constant profile must carry.** In a system with profile $\alpha$ the class $C_P$ has
$\alpha_P\sqrt L$ fibres spread evenly over the $L$ columns, and the column differences of the
ordered class pair $(P,Q)$ have density $\alpha_P\alpha_Q(1-|\theta|)$ at $\delta=\theta L$.
For $\delta\in(-L,L)\setminus\{0\}$ let $T(\delta)$ be the set of ordered type pairs $(P,Q)$
with $\delta\in D_{PQ}$. A pair $(P,Q)\in T(\delta)$ with $s\in P-Q$ uses the physical
difference $sL+\delta$. For $\delta\in(0,L)$ the same physical differences are used by the
pairs of $T(\delta-L)$, with shift sets moved by $-1$. By Lemma 2 and Theorems 1 and 3, with
$O(n)=o(L)$ exceptional $\delta$ or exceptional quadruples:

* (P1) *packing*: the sets $P-Q$ for $(P,Q)\in T(\delta)$ and $(R-S)-1$ for
  $(R,S)\in T(\delta-L)$ are pairwise disjoint (Lemma 2(3) with $j=0$ and $j=\pm1$);
* (P2) *reversal*: $T(-\delta)=\{(Q,P):(P,Q)\in T(\delta)\}$;
* (P3) *four columns*: for $(P,Q)\ne(R,S)$,
  $\sum_\delta\mathbf 1[(P,Q)\in T(\delta),(R,S)\in T(\delta-jL)]=N^{\rm nd}_j(P,Q,R,S)+O(n)$,
  and this is unchanged when $Q$ and $R$ are exchanged.

**Definition (packing law with overlaps).** For a profile $\alpha$: a measurable family of
probability laws $\lambda_\theta$, $\theta\in(0,1)$, on pairs $(I,I')$ of sets of ordered type
pairs, such that

* (M1) $\Pr[(P,Q)\in I]=\alpha_P\alpha_Q(1-\theta)$ and $\Pr[(P,Q)\in I']=\alpha_P\alpha_Q\theta$;
* (M2) almost surely the sets $P-Q$, $(P,Q)\in I$, and $(R-S)-1$, $(R,S)\in I'$, are pairwise
  disjoint;
* (M3) $I'$ under $\lambda_\theta$ has the law of the reversal of $I$ under $\lambda_{1-\theta}$;
* (M4) $\omega_j(P,Q,R,S)=\omega_j(P,R,Q,S)$ for all types and $j\in\{0,1\}$, where for
  $(P,Q)\neq(R,S)$
  $$\omega_0(P,Q,R,S)=\int_0^1\Pr[(P,Q),(R,S)\in I]+\Pr[(P,Q),(R,S)\in I']\,d\theta,\qquad
   \omega_1(P,Q,R,S)=\int_0^1\Pr[(P,Q)\in I,\ (R,S)\in I']\,d\theta,$$
  and $\omega_0(P,Q,P,Q)=0$.

(M1)–(M3) are the joint packing of all shift sets (the model of step 1, written here in
self-contained form; its normalisation in t-d63530767f may differ). (M4) is the four-column
constraint. *Necessity (paper).* Take systems with $L\to\infty$ whose difference densities
converge to those of $\alpha$. For each $L$ the empirical law of $(T(\delta),T(\delta-L))$ over
the $\delta$ in a short interval around $\theta L$ is a law on a fixed finite set. These laws
satisfy (M2), (M3) and the reversal-symmetric form of (P3) up to $o(1)$, by (P1)–(P3), and the
quantities in (M1) and (M4) are linear in them: $L^{-1}N_j^{\rm nd}$ is exactly the integral
of the co-occurrence probability. A weak-$*$ limit point therefore satisfies (M1)–(M4), with
$\omega_j=\lim L^{-1}N^{\rm nd}_j$. So a profile with no packing law with overlaps is not
realizable. The converse is not claimed.

**Proposition 4 (computation, exact).** For $(04)|(15)|2|3|6|7$ the profiles
$\alpha=v/\sqrt{\max_sv^{\mathsf T}A_sv}$ with $v=(1,1,1,1,1,1)$ and with
$v=(18,17,19,13,20,15)$ each have a packing law with overlaps. Hence the four-column
constraint (M4) excludes neither. The second direction is the numerical optimum of the
relaxation rounded to integers: its budgets are $1768,1750,1741,1393,1188,931,615,270$ and
$(w^{\mathsf T}\alpha)^2=6405281089/2762500000$, that is $w^{\mathsf T}\alpha=1.52271$, against
$1.52284$ for the optimum found numerically in upper-conditional §3c.

*The law.* Every shift set $P-Q$ of this partition lies in one residue class mod 4 (types
$A,B,2,3,6,7$ have residues $0,1,2,3,2,3$), and pairs in different classes never conflict.
[certificate.json](certificate.json) gives, for each of the two profiles and each class $c$, a
law $\mu_c$ on packings inside the class (first profile: 8, 6, 8, 6 sets with weights $1/6$
and $1/12$; second: 38, 26, 13, 26 sets, denominators dividing $221{,}000{,}000$). Let $\mu=\mu_0\otimes\mu_1\otimes
\mu_2\otimes\mu_3$ and

$$\lambda_\theta=(1-\theta)\,[\,I\sim\mu,\ I'=\varnothing\,]+\theta\,[\,I=\varnothing,\ I'\sim\operatorname{rev}\mu\,].$$

*Check.* (M1): every ordered pair has $\mu$-probability $\alpha_P\alpha_Q=v_Pv_Q/\max_sv^{\mathsf T}A_sv$
($1/6$ for the first profile). (M2): inside a
class the sets are packings; across classes shift sets are disjoint; $I$ and $I'$ are never
both non-empty, and translating all shift sets by $-1$ keeps them disjoint. (M3): both laws
are $\operatorname{rev}\mu$ with probability $\theta$ and $\varnothing$ otherwise. (M4):
$\omega_1\equiv0$, and
$\omega_0(P,Q,R,S)=\tfrac12\bigl(\mu[(P,Q),(R,S)]+\mu[(Q,P),(S,R)]\bigr)$, since
$\int_0^1(1-\theta)=\int_0^1\theta=\tfrac12$. The script verifies with exact rationals that
this vanishes on the 230 conflicting quadruples of types and satisfies
$\omega_0(P,Q,R,S)=\omega_0(P,R,Q,S)$ on all 1,296, with $\omega_0>0$ on 1,028 (first
profile) and on all (second profile) of the 1,066 free ones. The same script rechecks the budgets, the residue claim, the packing property of
all 28 sets and the 36 marginals.

*Why it works.* The conflict relation is crossing-invariant, so (M4) never asks a forbidden
overlap to be positive. Crossing maps two pairs in different residue classes to two pairs in
different classes, where independence gives the product of the four $\alpha$'s, a symmetric value; it maps two pairs in
one class to two pairs in one class, and the within-class laws have enough freedom (a linear
feasibility problem with 112 unknowns, solved here) to match
these.

**What this does and does not say.** The integrated four-column constraint is consistent with
both profiles, so with the relaxed means $1.5073\,m/\sqrt8$ and $1.52271\,m/\sqrt8$, above
$\beta m=1.5\,m/\sqrt8$. The laws are restricted to independent residue classes and to the
mixture form above; this restriction only makes the consistency statement stronger. Not
tested: (a) the exact (irrational) optimal profile, only its rounding; (b) the *localized* constraint, which keeps both side lengths of the parallelogram
$x-y=z-t=\delta$, $x-z=y-t=\delta'$ (Theorem 1 with windows records it through the weight
$(u-\operatorname{spread})_+$; (M4) integrates it out); (c) six-point and higher relations;
(d) integrality. Any of these could still exclude the partition.

## 4. What remains open for t-6e4b61e654

The decision itself. After this note and the report in the thread of t-6e4b61e654 (entry
11703: joint shift packing alone is feasible for this partition by interval colouring), two
natural relaxations beyond pair counting, the joint packing and the integrated four-column
identity, both fail to exclude $(04)|(15)|2|3|6|7$. The next tests are the localized
parallelogram constraint (b) above, formulated as a law on pairs $(\delta,\delta')$, and an
exact search for systems at sizes where the profile is visible; the degenerate terms of
Theorem 3 are the error terms such a formulation needs.

The follow-up settles the localized counting test at the exact maximizing
profile. Rational packing laws agree for both differences and for the sum
at every specified quadruple of distinct columns. The relaxed mean remains
\(0.5384040\ldots\sqrt M\). Realization by one fibre family remains open.
[Localized certificates and proof](../last-case/NOTES.md)

## Reproduction

From the repository root (standard library only, no network):

    python3 -IB experiments/erdos530/upper-block-34/four-column/enumerate_systems.py
    python3 -IB experiments/erdos530/upper-block-34/four-column/profile_certificate.py

`enumerate_systems.py` (about two minutes; log in `enumerate_systems.log`) enumerates every
admissible family, by depth-first search over the hereditary property, for:

| partition | $L$ | sizes | families (by size $0,1,2,\dots$) |
|---|---|---|---|
| (04)\|(15)\|2\|3\|6\|7 | 2 | all | 376 (1, 12, 66, 172, 123, 2) |
| (04)\|(15)\|2\|3\|6\|7 | 3 | all | 2,758 (1, 18, 153, 712, 1331, 542, 1) |
| (04)\|(15)\|2\|3\|6\|7 | 4 | $\le4$ | 7,898 (1, 24, 276, 1816, 5781) |
| (04)\|(15)\|2\|3\|6\|7 | 6 | $\le3$ | 7,347 (1, 36, 630, 6680) |
| (01)\|(34)\|(57)\|2\|6 | 3 | all | 911 (1, 15, 105, 374, 396, 20) |

In total 19,290 families, 5,334,645 comparisons of the two sides of (1), 928,235 pattern
comparisons, 24,895,010 comparisons of degenerate rows, 68,896 non-degenerate quadruples and
61,034 midpoint triples met, at most 8 same-column ordered pairs in one family, **zero
mismatches**.

On each family it compares the two sides of (1) for every quadruple of present types and
$j\in\{-1,0,1\}$ from the pair-difference histograms and from a direct four-fold loop, the
identity (2) pattern by pattern, every row of the table of Theorem 3, and Lemma 2(1)–(4). A
window selects a subfamily, which is admissible and is itself in the enumeration when sizes
are uncapped ($L=2,3$), so the windowed statements are covered there.
`profile_certificate.py` is described in Proposition 4. `certificate.json` was found with a
floating-point LP solver (SciPy/HiGHS; for the second profile followed by an exact rational
solve of the linear system with the free variables rounded to multiples of $10^{-6}$); only
its exact verification is used.
