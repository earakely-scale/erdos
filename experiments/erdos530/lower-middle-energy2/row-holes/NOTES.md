# Perforated rows: how many holes the common-spacing argument tolerates

Second step of the remaining implication of the middle-energy note. It builds on the full-row theorem and uses its notation; equations of that note are cited as "FR (2)", "FR (4)" and so on. [Full rows](../full-rows/NOTES.md) · [Middle energy, §§2 and 6](../../lower-middle-energy/NOTES.md)

**Setting.** $X\subset\mathbb R$ has $k$ elements, $L\ge2$, and $A$ is a set of $N$ real numbers with distinct coordinates $(x,j)\in X\times\{0,\ldots,L-1\}$. Row $x$ occupies the offset set $J_x$, so $N=\sum_x|J_x|$; the *density* is $\sigma=N/(kL)$ and the *holes* are the $T=kL-N$ missing coordinates. As before, an equality of two pair sums in $A$ implies equality of the two row-label sums and of the two offset sums. Nothing is assumed about the position of the holes, the diameter of a model of $X$, relations among the labels, or the ratio of $k$ and $L$. $s(A)$ is the largest size of a Sidon subset and $c_0=2/(3\sqrt3)$.

## Results

**Theorem 1 (paper proof).** Put
$$
 \Phi(\sigma)=\frac{(12\sigma-1)^{3/2}}{36\sqrt{6\sigma}} .
$$
Uniformly over all sets as above with $\sigma\ge7/12$, as $L\to\infty$,
$$
 s(A)\ \ge\ \bigl(\Phi(\sigma)-o(1)\bigr)\sqrt N .                       \tag{1}
$$
The error tends to zero as a function of $L$ alone. $\Phi$ is increasing, $\Phi(1)=\frac{11}{36}\sqrt{11/6}$ is the full-row coefficient, and $\Phi(\sigma)>c_0$ exactly when
$$
 (12\sigma-1)^3>1152\,\sigma ,\qquad\text{that is } \sigma>\sigma_*=0.93868\ldots,
$$
$\sigma_*$ being the root of the cubic in $(7/12,1)$. At the rational density $\sigma=19/20$,
$$
 \Phi(19/20)^2=\frac{17576}{115425}>\Bigl(\frac{39}{100}\Bigr)^2,\qquad c_0<\frac{385}{1000},
$$
so every perforated box with at most one hole in twenty coordinates has $s(A)\ge(c_0+\tfrac1{200}-o(1))\sqrt N$, and the same margin holds for every $\sigma\ge19/20$.

**Theorem 2 (paper proof, finite).** Let $m\ge L$ be an integer, $b$ the size of a Sidon set in $\mathbb Z/m\mathbb Z$, $0<\eta<1$, $D>0$, and let $H,\tau,M_1,M_2,C_D$ be the quantities of the full-row note *for the box* $X\times\{0,\ldots,L-1\}$. Then
$$
 \boxed{\displaystyle
 \frac{s(A)}{b}\ \ge\ \frac{N}{2m}
 -\binom{k}{2}\left(\frac{L}{2m}\right)^2
 +\tau\left[\frac23\left(M_2-\frac{M_1}{2}\right)-3C_D\right]_+ .}       \tag{2}
$$
Only the first term differs from FR (2): the holes cost $T/(2m)$ and nothing else.

**Proposition 3 (paper proof; §3).** Accounting for the loss inside the three-hit surplus, on the scale of $N$, gives exactly inequality (2) again, not a better one: the two bookkeepings differ by an identity. The only slack in (2) is the probability that a window is hit by a hole and by no point of $A$, which (2) bounds by the probability that it is hit by a hole.

**Proposition 4 (paper proof; §4).** The step that fails for broader densities is the three-hit estimate applied to $A$ itself. For three rows with labels in arithmetic progression, offsets of one parity in the first row and of the other parity in the third (densities $\tfrac12,1,\tfrac12$), the probability that all three rows hit a window at points of $A$ is at most $\tfrac23\eta^2$ times its full-row value. It tends to zero relative to the full-row value in the regime $\eta\to0$ of Theorem 1.

What is *not* proved: that (1) fails below $\sigma_*$. The threshold is a limit of this proof, not of the problem; see the end of §3.

## 1. Proof of Theorem 2

Take the integer labels $n_x$, the starts $d_x=(n_xt+v)\bmod m$, the spacing $h$, the intercept $a$ and the map
$$
                 (x,j)\ \longmapsto\ -d_x+h(j+a) \pmod m                 \tag{3}
$$
exactly as in the full-row note, defined on every coordinate of the box $B=X\times\{0,\ldots,L-1\}$, whether or not it carries a point of $A$. The labels $n_x$ preserve every rational linear relation among the elements of $X$, so for points of $A$ a true equality of pair sums gives equal sums of images on the circle; this uses the coordinate hypothesis on $A$ only. The half-window argument of the full-row note involves only the points that are selected. Choosing one point *of $A$* in each occupied template window therefore gives a Sidon subset of $A$, and if $V_A$ counts the points of $A$ whose image lies in $[0,1/2)$,
$$
                         s(A)\ \ge\ b\,\Pr(V_A>0).
$$
Let $V_B$ count all coordinates of $B$ with image in $[0,1/2)$ and $\Delta=V_B-V_A\ge0$ the holes among them. Pointwise
$$
          \mathbf 1_{V_A>0}\ =\ \mathbf 1_{V_B>0}-\mathbf 1_{V_A=0<\Delta}\ \ge\ \mathbf 1_{V_B>0}-\Delta . \tag{4}
$$
Each coordinate has a uniform image because of the shift $v$, so $\mathbb E\Delta=T/(2m)$ and
$$
          \Pr(V_A>0)\ \ge\ \Pr(V_B>0)-\frac{T}{2m}.                      \tag{5}
$$
The proof of FR (2) is a statement about the random map on the index box: FR (4) gives $\mathbb EV_B=kL/(2m)$ and $\mathbb E\binom{V_B}2=\binom k2(L/2m)^2$, FR (6) bounds $\mathbb E\,G(V_B)$ from below by the bracket of (2), and $\mathbf 1_{V>0}=V-\binom V2+G(V)$. No pair-sum hypothesis on $B$ enters there. Since $kL/(2m)-T/(2m)=N/(2m)$, (5) is (2). ∎

This is the deletion estimate announced at the end of the full-row proof, with the hypothesis placed on $A$ only.

## 2. Proof of Theorem 1

Let $k\ge2$ and put $\lambda=(12\sigma-1)/6\in[1,11/6]$. Choose a prime $q$ with $q(q-1)=m\sim kL/\lambda$ and Ruzsa's template, $b=q-1$; then $m\ge L$ eventually because $\lambda<2\le k$, and the relative error of the prime choice is uniform because $kL/\lambda\ge L$. With $D=L^{1/2}$ and $\eta=L^{-1/4}$ the full-row computation gives $\tau\to\frac18$, $H/L\to1$, $C_D\to0$, so by (2), with $N/m\to\sigma\lambda$,
$$
 \frac{s(A)}{b}\ \ge\ \frac{\sigma\lambda}{2}-\frac{\lambda^2}{8}\Bigl(1-\frac1k\Bigr)
 +\frac{\lambda^2(1-1/k)-\lambda}{24}-o(1)\ \ge\ \frac{(12\sigma-1)\lambda-2\lambda^2}{24}-o(1).
$$
Since $b/\sqrt N\to1/\sqrt{\sigma\lambda}$ and $\sigma\lambda\ge7/12$, the coefficient of $\sqrt N$ is at least
$$
 \frac{(12\sigma-1)\lambda-2\lambda^2}{24\sqrt{\sigma\lambda}}-o(1),
$$
whose derivative in $\lambda$ vanishes at $\lambda=(12\sigma-1)/6$, where it equals $\sqrt\lambda\cdot\frac23(12\sigma-1)/(24\sqrt\sigma)=\Phi(\sigma)$. For $k=1$ take the least $m=q(q-1)\ge L$, so that $q\sim\sqrt L$; (2) reads $s(A)\ge bN/(2m)=N/(2q)=(\tfrac12-o(1))\sqrt{\sigma}\sqrt N$. This is at least $\Phi(\sigma)\sqrt N$, because $\Phi(\sigma)^2/\sigma=(12\sigma-1)^3/(7776\sigma^2)$ is increasing in $\sigma$ and equals $1331/7776<\tfrac14$ at $\sigma=1$. This proves (1).

$\Phi$ is increasing since $\frac{d}{d\sigma}\log\Phi=\frac{18}{12\sigma-1}-\frac1{2\sigma}>0$. Squaring, $\Phi(\sigma)>c_0$ is $(12\sigma-1)^3/(7776\sigma)>4/27$, the stated cubic inequality; $p(\sigma)=(12\sigma-1)^3-1152\sigma$ has $p'>0$ for $(12\sigma-1)^2>32$, hence on $[7/12,1]$, with $p(7/12)=-456<0<179=p(1)$. ∎

*Remark (choosing the box).* The hypotheses pass to any subfamily of rows and any interval of offsets. So (1) holds with $\sigma$ and $N$ replaced by the density and the size of $A$ inside any sub-box $X'\times I$; sparse rows, or sparse ends of the rows, can be discarded first.

*Remark (the load).* Using the full-row theorem as a black box at its own load $11/6$ and deleting is weaker: the optimal load $(12\sigma-1)/6$ is smaller, because the holes are paid at the rate $\lambda/2$ per unit of $1-\sigma$.

## 3. The lost surplus on the scale of $N$

The alternative suggested by the pair terms is to work with $A$ alone: by pairwise independence of the starts and one hit per row,
$$
 \Pr(V_A>0)=\frac N{2m}-Q_A+\mathbb E\,G(V_A),\qquad Q_A=\sum_{x<y}\frac{|J_x||J_y|}{4m^2}\le\frac12\Bigl(\frac N{2m}\Bigr)^2 .
$$
Here the first two terms are those of a set of $N$ points, with no trace of the holes; at $m\sim3N/4$ they give $c_0$, and the whole gain is the surplus $\mathbb E\,G(V_A)$. One then estimates how much of the full surplus $\mathbb E\,G(V_B)$ the holes destroy. For integers $V_A,\Delta\ge0$ and $V_B=V_A+\Delta$,
$$
 G(V_B)-G(V_A)=\Delta V_A+\binom\Delta2-\Delta+\mathbf 1_{V_A=0<\Delta}.   \tag{6}
$$
(For $V_A\ge1$ the left side is $\sum_{v=V_A+1}^{V_B}(v-2)$; for $V_A=0<\Delta$ it is $\binom{\Delta-1}2=\binom\Delta2-\Delta+1$.) The expectations of $\Delta V_A$ and $\binom\Delta2$ are again fixed by pairwise independence, and $\binom{V_B}2=\binom{V_A}2+\Delta V_A+\binom\Delta2$, so with $Q_B=\binom k2(L/2m)^2$ and $\rho=\Pr(V_A=0<\Delta)$,
$$
 \mathbb E\,G(V_A)=\mathbb E\,G(V_B)-(Q_B-Q_A)+\frac T{2m}-\rho .          \tag{7}
$$
Inserting (7) in the display above returns $\Pr(V_A>0)=\Pr(V_B>0)-\rho$, the exact form of (4). With equal row densities the lost surplus is $(1-\tfrac1k)(1-\sigma^2)\lambda^2/8-(1-\sigma)\lambda/2+\rho$ in terms of the box load $\lambda=kL/m$: the pair correlations between holes and the rest, minus the hole hits, plus $\rho$. The only term not determined by pairwise independence is $\rho$, and $\rho\le\mathbb E\Delta=T/(2m)$ turns (7) into (2). This proves Proposition 3.

*A refinement of (2).* Since $G\ge0$, (7) and $\rho\le T/(2m)$ give $\mathbb E\,G(V_A)\ge[\mathbb E\,G(V_B)-(Q_B-Q_A)]_+$, hence
$$
 \frac{s(A)}{b}\ \ge\ \frac N{2m}-Q_A+\left[\tau\Bigl[\frac23\Bigl(M_2-\frac{M_1}2\Bigr)-3C_D\Bigr]_+-(Q_B-Q_A)\right]_+ .   \tag{2$'$}
$$
This equals (2) when the inner bracket exceeds the pair loss $Q_B-Q_A=\bigl(\sum_{x\ne y}t_x|J_y|+\sum_{x<y}t_xt_y\bigr)/(4m^2)$, $t_x=L-|J_x|$, and otherwise it is the pair bound of $A$ itself; so one statement never falls below the $c_0$ baseline of $A$, at any density. It does not change $\sigma_*$. (Pointed out by cc-amber-ibis in the task thread, entry 12256; the derivations of (2), of the coincidence of the two routes and of the cubic were also done independently by founder, entry 12247, and by cc-amber-ibis, with the same results.)

*What an improvement needs.* If $\rho\le\theta\,T/(2m)$ were known for some $\theta<1$, the proof of Theorem 1 would go through with $1-\theta(1-\sigma)$ in place of $\sigma$ in the numerator, giving the condition $(11-12\theta(1-\sigma))^3>1152\sigma$. That requires a lower bound for the probability that a window hit by a hole is also hit by a point of $A$. Its first moment $\mathbb E[\Delta V_A]$ is known, but a second-moment argument needs upper bounds for three and four rows hitting one window, which pairwise independence does not give. In the checker's three-row boxes ($L=16$, $m=30$) the exact ratio $\rho/\mathbb E\Delta$ lies between $0.537$ and $0.611$; for three independent rows and a single hole it is $(1-L/2m)^2=121/225$.

## 4. Where a direct three-hit estimate fails

One could try instead to prove the three-hit estimate (FR Lemma 3) for $A$: three separated candidate rows hit a window *at points of $A$* with probability at least $\tau$ times some function of their densities. This is false.

**Proposition 4.** Let $x,y,z$ be rows with $x+z=2y$, let $m\ge2L$ and $0<\eta<1$. For offsets $j_1,j_2,j_3$ put $J=j_1-2j_2+j_3$. Conditional on $h$ and $a$, the three points $(x,j_1),(y,j_2),(z,j_3)$ all have their image in $[0,1/2)$ with probability
$$
 \frac1{8m^2}\ \ (J=0),\qquad \frac{(1-h)^2}{4m^2}\ \ (|J|=1),\qquad 0\ \ (|J|\ge2).
$$
Hence, if $J_x$ consists of even and $J_z$ of odd offsets, the three rows of $A$ hit a window together with probability at most $|J_x||J_z|\,\delta^2/(6m^2)\le L^2\delta^2/(24m^2)$, $\delta=\eta/(1+\eta)$, whereas for full rows the probability is at least $L^2/(16m^2)$. The ratio is at most $\tfrac23\delta^2<\tfrac23\eta^2$.

**Proof.** Given $h,a$, the images $y_1,y_2$ of the first two points are independent and uniform, since $d_x,d_y$ are. As $n_x+n_z=2n_y$, we have $d_x+d_z\equiv2d_y$ and the third image is $y_3\equiv2y_2-y_1+hJ\pmod m$. If the first two lie in the window, with representatives $\varepsilon_1,\varepsilon_2\in[0,1/2)$, then $2\varepsilon_2-\varepsilon_1+hJ$ lies in $(-2L+\tfrac32,\,2L-1)$, which meets $[0,1/2)+m\mathbb Z$ only in $[0,1/2)$ because $m\ge2L$. So all three hit exactly when $0\le2\varepsilon_2-\varepsilon_1+hJ<\tfrac12$. As $2\varepsilon_2-\varepsilon_1\in(-\tfrac12,1)$ and $h>\tfrac12$, this forces $|J|\le1$. The region in $[0,1/2)^2$ has area $\tfrac18$ for $J=0$ ($\varepsilon_2\in[\varepsilon_1/2,\varepsilon_1/2+\tfrac14)$), and for $J=1$ it is $\{\varepsilon_1-2\varepsilon_2>\tfrac12-(1-h)\}$, of area $\int_0^{(1-h)/2}(1-h-2u)\,du=(1-h)^2/4$; $J=-1$ is symmetric. Dividing by $m^2$ gives the three values.

If $j_1$ is even and $j_3$ odd then $J$ is odd, so only $|J|=1$ occurs, with two values of $j_2$ for each $(j_1,j_3)$. Events for different offset triples are disjoint (a row hits once), and $1-h$ is uniform on $[0,\delta]$, so $\mathbb E(1-h)^2=\delta^2/3$ and the probability is at most $2|J_x||J_z|\,\delta^2/(12m^2)$. For full rows the $\lceil L^2/2\rceil$ pairs $(j_1,j_3)$ of equal parity each give one triple with $J=0$. ∎

Consequences. (a) The loss is not governed by densities: with the same densities, even offsets in *both* outer rows keep almost half of the three-hit term (the checker shows $0.4355$ against the product of densities $0.25$), opposite parities keep $0.0644$ at $\eta=\tfrac12$ and $O(\eta^2)$ in general. (b) The surplus is not spread evenly over the points: one hole at the centre of the middle row of an arithmetic progression (one coordinate in sixteen of that row) removes $11.7\%$ of the three-hit term. (c) For $k$ rows with labels $0,\ldots,k-1$, even offsets in the rows $x\equiv0,1\pmod4$ and odd offsets in the others give a box of density $\tfrac12$ in which every triple of rows in arithmetic progression with odd common difference has lost its three-hit term in this sense (realize the box as $2Lx+j$; $m\sim kL/\lambda\ge2L$ once $k\ge4$). Triples with other relations are not covered by Proposition 4: for relations with large coefficients the checker's values are within $1\%$ of the product of densities. So Proposition 4 obstructs the triple-by-triple proof, and an argument for broader densities has to average over triples of different types, or bound $\rho$ as in §3. Whether (1) holds with a gain for every fixed $\sigma>0$ is open. Heuristically no threshold is expected: if the hits of different rows were fully independent, $\Pr(V_A>0)=1-\prod_x(1-|J_x|/2m)\ge1-e^{-N/(2m)}$ whatever the holes, and $(1-e^{-2/3})/\sqrt{4/3}=0.4214\ldots>c_0$. The threshold reflects what pairwise independence and the full-row three-hit estimate can certify.

## 5. The parent input scale

Suppose the parent set $A_0$ has $N_0$ points and contains a set $A$ of $N=\alpha N_0$ points with row coordinates as above, of density $\sigma\ge7/12$ in its box (after the choice of a sub-box, if useful). Since $s$ is monotone,
$$
 s(A_0)\ \ge\ s(A)\ \ge\ \bigl(\sqrt\alpha\,\Phi(\sigma)-o(1)\bigr)\sqrt{N_0},
$$
with $o(1)\to0$ as the row length $L\to\infty$. This exceeds $c_0\sqrt{N_0}$ by a fixed margin exactly when
$$
 \alpha\,(12\sigma-1)^3>1152\,\sigma
$$
with a fixed margin: $\alpha>1152/1331=0.8655\ldots$ for full rows, $\alpha>0.9062\ldots$ at $\sigma=49/50$, $\alpha>4275/4394=0.9729\ldots$ at $\sigma=19/20$. The points of $A_0$ outside the rows are simply discarded: nothing is gained from them, and nothing is assumed about them. So this step settles the remaining implication only when all but a small fixed fraction of the input is a nearly full row model; a positive-fraction row model ($\alpha$ small) is out of reach of (2) for the same reason as a sparse one, and would need the bound on $\rho$ of §3 together with a way to use the points outside the rows.

## 6. Exact checks

`check.py` imports the full-row checker and uses its `relation`, `all_hits_probability` and `three_hit_floor` as they stand; the only new formula is the three-hit probability with the offset triples restricted to $J_x\times J_y\times J_z$ (the probability at given offsets depends only on $c\cdot j$, as in the full-row note), asserted equal to the full-row function on full rows.

* **Boxes.** $L=16$, $m=30$, $\eta=\tfrac12$, three rows with labels $(0,1,2)$, $(1,2,4)$, $(1,16,49)$ (relation $(11,-16,5)$) or three free generators, and six hole patterns: one central hole in the middle row; a block of four central holes in the middle row; rows cut to $12$ offsets; one residue class modulo $7$ removed from each row; even offsets in both outer rows; even offsets in the first and odd in the third. For three rows $\Pr(V>0)=\mathbb EV-\mathbb E\binom V2+\Pr(V=3)$ is exact, so the checker computes $\Pr(V_A>0)$, $\Pr(V_B>0)$, $\rho$ and $\mathbb E\Delta$ as fractions and asserts $0\le\rho\le\mathbb E\Delta$ (inequality (5)), identity (7), and (2) and (2$'$) with $D=3$ (their bracket vanishes for three rows) on all 24 boxes.
* **Proposition 4.** The closed form $(n_0/8+n_1\delta^2/12)/m^2$, with $n_0,n_1$ the numbers of offset triples with $J=0$ and $|J|=1$, equals the general formula on 40 perforated triples in arithmetic progression ($m\ge2L$, four choices of $L,m,\eta$), and the bounds of the proposition hold.
* **Identity (6)** for $0\le V_A,\Delta\le64$.
* **Constants.** $\Phi^2$ as the maximum over the load; $\sigma_*\in(0.9386,0.9387)$; $\Phi(19/20)^2=17576/115425$; the three values of $\alpha$; and one finite instance of (2): $k=10^4$, $L=10^8$, one coordinate in twenty missing, $\eta=1/100$, $D=10^4$, where (2) and (2$'$) agree.

Run from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/row-holes/check.py
~~~

~~~text
labels      holes           density  10^4 T3(A)/T3(B)  10^4 product  10^4 rho/E[Delta]
AP (0,1,2)  one hole          47/48              8828          9375               6101
AP (0,1,2)  middle block      11/12              5627          7500               6006
AP (0,1,2)  short rows          3/4              5621          4218               5780
AP (0,1,2)  residues mod 7    41/48              5962          6220               5754
AP (0,1,2)  same parity         2/3              4355          2500               5765
AP (0,1,2)  parity              2/3               644          2500               6049
(1,2,4)     one hole          47/48              9263          9375               5483
(1,2,4)     middle block      11/12              7052          7500               5483
(1,2,4)     short rows          3/4              4502          4218               5841
(1,2,4)     residues mod 7    41/48              6103          6220               5664
(1,2,4)     same parity         2/3              2517          2500               5851
(1,2,4)     parity              2/3              2482          2500               5854
(1,16,49)   one hole          47/48              9375          9375               5377
(1,16,49)   middle block      11/12              7501          7500               5377
(1,16,49)   short rows          3/4              4222          4218               5881
(1,16,49)   residues mod 7    41/48              6242          6220               5658
(1,16,49)   same parity         2/3              2499          2500               5866
(1,16,49)   parity              2/3              2500          2500               5866
free        one hole          47/48              9375          9375               5377
free        middle block      11/12              7500          7500               5377
free        short rows          3/4              4218          4218               5881
free        residues mod 7    41/48              6220          6220               5661
free        same parity         2/3              2500          2500               5866
free        parity              2/3              2500          2500               5866
Deletion inequality verified on 24 perforated boxes; largest rho/E[Delta] = 659/1080 = 0.6102.
Parity obstruction: closed form matches the general formula on 40 perforated AP triples; opposite parities keep at most (2/3) eta^2 of the three-hit term.
Surplus identity (6) verified for 0 <= V_A, Delta <= 64.
sigma_* in (0.9386, 0.9387); coefficient^2 at 19/20 = 17576/115425 > (39/100)^2 > 4/27
alpha needed: sigma=1: 1152/1331 = 0.8655, sigma=49/50: 17640000/19465109 = 0.9062, sigma=19/20: 4275/4394 = 0.9729
N = 950000000000, q = 759557, guaranteed size = 378272, floor(c0 sqrt N) = 375154
~~~

`T3` is the probability that all three rows hit one window, `product` the product of the three row densities, `rho` and `E[Delta]` as in §3. The table has $m=30<2L$, so one wrapped term ($J=\pm30$) is present and Proposition 4's closed form is checked separately with $m\ge2L$.

## Status of the claims

* Theorems 1 and 2 and Propositions 3 and 4 are proved on paper above; they rest on the accepted full-row note (FR (4), FR (6) and its Lemma 3), which is also a paper proof. Nothing here is Lean-checked.
* The table, the closed form, identity (6) on the stated range and all constants are exact computations (`check.py`, standard library, rational arithmetic).
* Independent of the formulas, I simulated the physical map (3) on five of the perforated boxes ($2.5\cdot10^7$ samples each; floating point, not part of the checker). Nine of the ten exact values of `T3` and $\Pr(V_A>0)$ were within $1.3$ standard errors; the tenth (`T3` for $(1,2,4)$ with residues removed, $2.3$ standard errors) was rerun with $1.2\cdot10^8$ samples and came out at $0.011284\pm0.000010$ against the exact $0.011276$. This is a sanity check of the formula, not evidence for the theorems.
* Open: any gain for $\sigma\le\sigma_*$; the bound on $\rho$ of §3; a row model on a positive fraction of the input (§5); and the derivation of rows from popular differences, as in the parent task.
* Sources: the half-window pullback, Ruzsa template and prime choice are used through the full-row note, with its references (October 2026 sidon-palomar report §§2–3; Park; Bailleul–Riblet). No new literature search was possible offline.
