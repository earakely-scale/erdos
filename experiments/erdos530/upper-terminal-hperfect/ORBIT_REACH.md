# Window width and the preceding reduction (Erdős #530, P8g)

This note extends the Cauchy–Schwarz estimate of [BOUND §4](BOUND.md) from
windows of width $O(m)$ to every width $W\le M$. It then asks whether the
estimate excludes the host of [ORBIT_WINDOW](ORBIT_WINDOW.md), whose single
five-wheel has an orbit window of width $B_\sigma=3H+31\approx3M/4$ holding
$w^*\ge m/16$ live sites.

**Summary.**

- **[paper proof]** The estimate holds with an explicit dependence on $W$
  (R1, R2). It gives $o(m)$ live sites exactly when $W=o(m^{7/4})$ (R3).
- **[paper proof]** Hence $w^*=o(m)$ on full-chain final graphs whenever
  every occurring $B_\sigma$ is $o(m^{7/4})$. This is the same exponent
  as ORBIT_WINDOW (1) at $g_\sigma=1$, so the preceding reduction adds
  independence from $g_\sigma$ and nothing at larger scales.
- **[paper proof]** At ORBIT_WINDOW's width $B_\sigma\asymp M$ the estimate
  is vacuous, and **no** estimate that uses the window width alone can give
  $o(m)$ there. The failing step is the edge term $3u^2l/2$ of BOUND (1).
  Any realization must already carry all but $O(m^{7/8})$ of the middle unit
  pairs as edges of the preceding graph (§3). One rule-4 Yes on a unit record
  pair supplies such a matching.
- **[open]** Whether a full-chain output contains ORBIT_WINDOW's host stays
  open. The counting route of BOUND §4 cannot decide it.
  [ORBIT_REACH2](ORBIT_REACH2.md) reduces it to a load question (Q) on
  dense Sidon targets.
- **[exact computation]** [orbit_reach.py](orbit_reach.py) checks (R1)–(R3)
  in integer arithmetic on BOUND §5's two prime rows and on ORBIT_WINDOW's
  rows $L=6,7,8$. It also replays the $L=6$ host under the preceding
  refinement.

## 1. The estimate at width $W$ [paper proof]

**Setting.** We use the second reduction of
[upper-slope §1](../upper-slope/NOTES.md). It is the ordinary five-rule
refinement at level $l=\lceil m^{1/4}\rceil$ on a first container of size
$n\le6m^{9/8}$. Its output is $F_1\cup U_1$ with $|F_1|\le12n/l\le72m^{7/8}$
and $|F_1\cup U_1|<4m$. The final refinement starts from $C=F_1\cup U_1$.
At termination, rules 1, 3 and 5 are ineligible. The ordinary cutoffs are
$(T_1,\ldots,T_5)=(l,l,l^2,l^2,l^3)$, so every vertex of $U_1$ has graph
degree below $l$, fewer than $l^2$ stored triples and fewer than $l^3$
active four-sets. These are the terminal conditions of BOUND §4.
[Cutoff table](../upper-marginal-sharp/terminal/reach_fastrefine.py)
· [Rule table, §1](../upper-canonical-deletion/NOTES.md)

Let $H'\subseteq F_1\cup U_1$ lie in an interval $[x,x+W]$. Write
$u=|H'\cap U_1|$ and $f=|H'\cap F_1|$.

**Claim (R1).**
$$
 u(u-1)^2\le(2W-1)\bigl(2(u-1)+2l^3+8l^2+12ul\bigr). \tag{R1}
$$

*Proof.* Sums of two distinct live sites of $H'$ lie in
$[2x+1,2x+2W-1]$, which has $2W-1$ values. Let $r_s$ count the unordered
pairs with sum $s$. Then $\sum_sr_s=B=\binom u2$, and
$\sum_sr_s^2=B+2Q'$. Here $Q'$ counts unordered pairs of distinct pairs
with equal sum. Such pairs are disjoint and form an additive four-set
$a<b<c<d$. Its only equal-sum pairing is $a+d=b+c$, so $Q'\le Q$, the
number of additive four-sets among these $u$ sites. Cauchy–Schwarz gives
$B^2\le(2W-1)(B+2Q)$. BOUND (1) gives $Q\le ul^3/4+ul^2+3u^2l/2$, from
the three terminal conditions above. Substituting and multiplying by
$4/u$ gives (R1). $\square$

**Claim (R2).** If $l\ge4$, then
$$
 u\le\max\bigl(4W^{1/3}l,\ 15\sqrt{Wl}\bigr),\qquad
 f\le\min\Bigl(72m^{7/8},\ \tfrac12\bigl(1+\sqrt{1+8W}\bigr)\Bigr). \tag{R2}
$$

*Proof.* For $u\ge2$ we have $u(u-1)^2\ge u^3/4$. Using $8l^2\le2l^3$ and
$2(u-1)\le2ul$, the right side of (R1) is at most $2W(4l^3+14ul)$. So
$u^3\le32Wl^3+112Wul$. If the first term is the larger, then $u^3\le64Wl^3$.
Otherwise $u^2\le224Wl<225Wl$. The record $F_1$ lies in the Sidon target,
so its positive differences are distinct. Hence $\binom f2\le W$. $\square$

**Claim (R3).** Let $W_*$ be the least $W$ for which $u=m$ satisfies (R1).
Then
$$
 \frac{m^2}{225\,l}<W_*\le\frac{m^2}{l}+1 .
$$
So (R1) bounds $u$ by $o(m)$ exactly on widths $W=o(m^2/l)=o(m^{7/4})$.

*Proof.* The lower bound follows from (R2). Below $m^2/(225l)$ we have $15\sqrt{Wl}<m$, and $4W^{1/3}l<m$ because $64l^2<225m$ (as $l^2\le4\sqrt m$).
For the upper bound, put $W=\lfloor m^2/l\rfloor+1$. Then
$(2W-1)\cdot12ml\ge24m^3-12ml\ge m(m-1)^2$. $\square$

On the five rows in §4, $m^2/(lW_*)$ lies between 24.0 and 24.2. This
matches the leading behaviour $u\approx\sqrt{24Wl}$ of (R1).

**Width alone cannot do better at $W\asymp M$.** The chain covers Sidon
targets $I\subseteq C$ of size at least $c\,m$, with $c=4/5$ in the
finite row ([upper-slope §1](../upper-slope/NOTES.md)). Divide $[1,M]$
into $k$ intervals of width $\lceil M/k\rceil$. One of them contains at
least $cm/k$ sites of $C$. So on widths $\Theta(M)$, any bound that uses
only the width is $\Omega(m)$. The edge term of (R1) makes the estimate
lose earlier, at $m^{7/4}$.

## 2. Consequence for $w^*$ and $Nw^*\nu$ [paper proof]

An orbit window of [SIGFOLD](SIGFOLD.md) §§2.2–2.3 is a set
$\{x\in U\cap O:r-B_\sigma<f_\sigma(x)\le r\}$. Without reflections
$f_\sigma(x)=x$, so the window is one interval of width $B_\sigma-1$. With a
reflection $f_\sigma(x)=|x-s_1/2|$, and the window's preimage can be **two**
distant intervals,
$(s_1/2+r-B_\sigma,\,s_1/2+r]$ and $[s_1/2-r,\,s_1/2-r+B_\sigma)$, even
inside one orbit. For example, with $s_1=102$, $g_\sigma=1$, $B_\sigma=2$
and $r=40$, the sites $11$ and $91$ both have $f_\sigma=40$. (Correction by
cx-brisk-tern, review 63459.) Each side lies in an interval of width at most
$B_\sigma-1$. Applying (R2) with $W=B_\sigma$ to each side, and counting the
record sites $F_1$ once over both sides, gives
$$
 w_\sigma\le72m^{7/8}+2\max\bigl(4B_\sigma^{1/3}l,\ 15\sqrt{B_\sigma l}\bigr),
$$
and with translations only, one copy of the max suffices,
$w_\sigma\le72m^{7/8}+\max(4B_\sigma^{1/3}l,15\sqrt{B_\sigma l})$.
So if $B_*=\max_\sigma B_\sigma=o(m^{7/4})$, then $w^*=o(m)$, and
$Nw^*\nu_{\rm nhp}=o(m)$ whenever $N\nu_{\rm nhp}=O(1)$.

ORBIT_WINDOW (1) gives $w^*=O(L(1+\sqrt{b_*}))$ with $b_*=\max B_\sigma/g_\sigma$
and $L=\lceil m^{1/8}\rceil$. It needs $b_*=o(m^{7/4})$, which is the same
scale when $g_\sigma=1$. The bound here does not depend on $g_\sigma$, but
it does not reach larger windows.

## 3. ORBIT_WINDOW's host [paper proof]

For that host $B_\sigma=3H+31\approx3m^2/4$, which is above $W_*$ by a
factor between 471 and 1,155 on the checked rows. There (R1) allows at least
$4m$ live sites, so it gives no bound. The step that fails is the
**edge term** $3u^2l/2$ of BOUND (1). Four-sets containing a graph edge of
the preceding output are counted with no cost, and the middle band can
supply $\Theta(m^2)$ of them.

**Claim (R4).** Suppose a full-chain output $C=F_1\cup U_1$ contains all
$2P$ middle sites of the host. Then all but at most $k_0+72m^{7/8}$ of the
$P$ middle unit pairs are graph edges of the preceding output. Here
$\binom{k_0}2<4m(l^3/4+l^2+l/2)$, so $k_0=O(m^{7/8})$.

*Proof.* Each middle site belongs to exactly one middle unit pair, so at
most $|F_1|\le72m^{7/8}$ of the pairs meet $F_1$. Take the $k$ pairs that lie
in $U_1$ and are not edges. Any two of them form an additive four-set, a
rectangle $\{a,a+1,b,b+1\}$. By BOUND §4, a four-set with neither a stored
triple nor a graph edge is active. At most $|U_1|l^3/4$ four-sets are
active, and at most $|U_1|l^2$ contain a stored triple. Each remaining
rectangle contains a cross edge, that is, an edge between two different
rows. Such an edge lies in one rectangle of this family. There are fewer
than $|U_1|l/2$ edges, and $|U_1|<4m$. $\square$

Nothing in the preceding reduction rules out such a matching. A single
rule-4 Yes on a unit pair of the target inserts an edge on every unit
pair that is disjoint from the mark and whose four-set with the mark is
active at the Yes step (the rule table, [upper-canonical-deletion §1](../upper-canonical-deletion/NOTES.md)).
In the control of §4 this covers all $P$ middle pairs. ORBIT_WINDOW's own host contains such a pair, the mark of its
rim edge of length one. So reachability now asks whether a full-chain
output can contain the host, including a target of size at least $cm$
and the first reduction from $[M]$. That question is **[open]**.
[ORBIT_REACH2](ORBIT_REACH2.md) (P8h) reduces it to question (Q) there:
$\Theta(m)$ middle sites off a dense target with $I$-quad load $O(m^{7/8})$.

## 4. Exact checks [exact computation]

From this directory run

```sh
python3 -IB orbit_reach.py > /tmp/erdos530-orbit-reach.log
cmp orbit_reach.log /tmp/erdos530-orbit-reach.log
```

**Part A** works in exact integer arithmetic on five rows. Two are BOUND
§5's prime rows, $p=50{,}021$ and $250{,}007$ with $m=8p$. The other three
are ORBIT_WINDOW's rows $L=6,7,8$ with $m=L^8$. For each row the script
computes $l$ and the largest $u$ allowed by (R1) at the widths $m$,
$\lfloor m^{3/2}\rfloor$, $M/64$, $3\lfloor M/4\rfloor+31$ and $M$. It uses binary search,
which is valid because (R1)'s defect is convex in $u$. It asserts
(R2) exactly, as $u^3\le64Wl^3$ or $u^2\le225Wl$ in integers, computes $W_*$ and asserts both inequalities of (R3).
It also asserts that (R1) allows at least $4m$ sites at ORBIT_WINDOW's
$B_\sigma$.

**Part B** rebuilds the $L=6$ host with the construction of
[orbit_window.py](orbit_window.py), using its `et_site`. It checks the
following.

- The middle band alone has exactly $\binom P2$ four-sets ($P=166$), and
  all of them are rectangles of unit pairs.
- The band satisfies the Cauchy–Schwarz step.
- With the unit matching as the graph, none of the band's four-sets is
  edge-free.
- At the true preceding level $l=36$ the ordinary refinement stops at once
  on the host. The record is empty, there are no edges, and all 1,058 sites
  stay live, because every load is below $l^2$ and $l^3$. So at this row the
  terminal conditions of the preceding reduction do not exclude the host.
- **Mechanism control.** At $l'=14$, with $T_4+1<l'^2\le T_4+1+P$, only unit
  pairs are heavy. One rule-4 Yes on the unit mark $(1,2)$ records it and
  inserts 202 edges of length one, including all 166 middle pairs. The two
  recorded sites leave the live set, so the output's live sites are the host
  minus $\{1,2\}$ and live plus record is the whole host. This is
  the matching required by (R4). The level $l'$ is not the chain's level.
  It stands in for the asymptotic regime $P\gg l^2$, which is too large to
  enumerate.

A run took 3.9 s wall time and 215,240 KiB peak RSS (GNU time). A second
run reproduced the log byte for byte. [Exact output](orbit_reach.log)
