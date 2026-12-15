# Four consecutive one-copy vertices on odd cycles

**Theorem [proved from exact computation].** For every $k\ge3$, every generic maximum-weight rule on $C_{2k+1}$ and every pattern, the split average satisfies $\mu\le k$. This settles case $(\Omega)$ with four consecutive one-copy vertices for every run structure, including the all-one pattern. Every Bernstein coefficient of the rank inequality is therefore nonnegative on the original box. On $C_5$ the maximum coefficient deficit is $1/8$, witnessed by $\mu=17/8$. [Coefficient identity and five-cycle controls](NOTES.md)

The proof replaces three consecutive double-copy vertices by one, and tests local restrictions of the maximum-weight rule whenever four consecutive vertices occur in exactly one copy. A window of at most 18 vertices suffices, independently of the exterior.

## 1. Shortening three double-copy vertices [proved]

Use positive weights $a$ for which each induced graph has a unique maximum-weight independent set $f(Y)$. Write $h(Y)=\{v:v\in f(Y\cup\{v\})\}$. At full support the vertices occur twice ($D$) or once ($O$). A uniform subset $S\subseteq O$ gives copies $A=D\cup S$, $B=D\cup(O\setminus S)$, and $K=h(A)\cap h(B)$. Thus $\mu=\mathbb E|K|$. For a pattern with zeros, $K$ counts only vertices in the support. Deleting any zero leaves an even path, and Lemma E bounds the expected count on each edge of its perfect matching by one. [Definitions and Lemma E](NOTES.md#1-the-edge-lemma-proved)

Suppose $p,x,y,z,q$ occur in that cyclic order, $x,y,z\in D$, and the cycle has length at least seven. For the moment fix the selected independent set on the exterior of this triple. Write $i,j\in\{0,1\}$ for its selections of $p,q$ and $u,v,w$ for the weights of $x,y,z$. The best contribution $F_{ij}$ of the triple is

| $ij$ | $00$ | $10$ | $01$ | $11$ |
|---|---|---|---|---|
| $F_{ij}$ | $\max(v,u+w)$ | $\max(v,w)$ | $\max(v,u)$ | $v$ |

These are the available choices among the middle vertex, either end, and both ends. Put
$$
c=F_{10}+F_{01}-F_{11},\qquad
d_p=F_{11}-F_{01},\qquad d_q=F_{11}-F_{10},\qquad t=F_{00}-c.
$$
The four entries give $F_{ij}=c+i d_p+j d_q+t\mathbf1_{i=j=0}$. If $v>u+w$, the middle vertex dominates and the bound follows from Lemma D. Equality contradicts genericity on the triple. Otherwise $t=\min(u,v,w,u+w-v)>0$. [Dominant-vertex proof, Lemma D](NOTES.md)

Replace the triple by one always-present vertex $b$ of weight $t$ adjacent to $p,q$. Add $d_p,d_q$ to the two exterior weights. For any availability containing the triple, maximizing over the exterior now gives exactly the old exterior choice. Indeed, $b$ contributes $t$ precisely when both boundary vertices are unselected, and adding the constant $c$ recovers the original optimum for each exterior choice. Two different maximizing exterior choices would yield two different old optima. The choice of $b$ is also unique.

If an adjusted exterior weight is nonpositive, its vertex cannot occur in any of these unique optima. Removing it would weakly improve the score. This holds also when that vertex is forced available, so it is absent from $K$ on every split. A perfect matching of the cycle minus that vertex and Lemma E give $\mu\le k$. Otherwise all the short-cycle weights are positive. Every optimum with $b$ present is strict. Finitely many comparisons permit an arbitrarily small perturbation preserving all those optima and avoiding every equality between distinct subset sums. This gives a generic rule on the shorter cycle, including subsets without $b$.

The exterior memberships in $h$ agree in the two cycles, by applying the same equality of optima after forcing any exterior vertex. Inside the triple, $K$ contains at most one vertex unless both copies select $x,z$. In that case both copies omit $p,q$ and select $b$ on the short cycle. The one-copy vertices and their split are the same, and hence
$$
|K|\le 1+|K'|,\qquad \mu\le1+\mu'.
$$
In particular a bound on the cycle two vertices shorter suffices whenever $D$ contains three consecutive vertices.

Each shortening removes two vertices from a $D$-run. A fully shortened run has one vertex if its original length was odd and two if it was even. When $O$ and $D$ are both nonempty, write $m$ for $|O|$ plus these remaining lengths. Set $m=n$ when $D$ is empty. The case $O=\varnothing$ has $K=f(V)$. Once the bound is known on the odd cycles through length $b_0\ge7$, every pattern with $m\le b_0$ on an odd cycle of length at least seven is covered. Start shortening above $b_0$ and stop on reaching $b_0$, or earlier if a dominant or missed vertex gives the bound.

## 2. A finite certificate using only the weight orientation [proved]

A window is a whole cycle or a consecutive path in it. A bit on each window edge records which end has the larger weight. Adjacent weights differ by genericity on that edge. We can assume $a_i<a_{i-1}+a_{i+1}$ everywhere, since a dominant vertex settles the pattern and equality gives a tie on three vertices.

For an availability $Y$ on the window, enumerate independent subsets $I\subseteq Y$. Retain a candidate only if it passes the following necessary conditions wherever all vertices used in the exchange lie inside the window.

1. An available unselected vertex has a selected neighbour, since otherwise it could be added.
2. If it has just one selected neighbour, that neighbour is heavier. Otherwise replacing the neighbour increases the weight.
3. If $i\in I$ and both neighbours are available, at least one of the two vertices at distance two is selected. Otherwise replacing $i$ by its neighbours increases the weight by $a_{i-1}+a_{i+1}-a_i>0$.

For rules 1 and 2 on a path, test vertices with both neighbours in the window. For rule 3, test vertices with both distance-two neighbours in the window. Therefore the restriction of the true optimum passes for **every exterior availability and selection**. This remains true when the exterior connects the two ends. Let $U(Y)$ be the union of the candidates. Define $H(Y)=\{v:v\in U(Y\cup\{v\})\}$. For each split on the window let
$$
T(S)=H(D\cup S)\cap H(D\cup(O\setminus S)).
$$
Every realization of the exterior gives $K\cap W\subseteq T(S)$, where $W$ is the window. With $N=2^{|O|}$, let $b_v$ count the splits with $v\in T(S)$. Then $N\Pr(v\in K)\le b_v$.

For an edge $e=uv$ put $s_e=1-\Pr(u\in K)-\Pr(v\in K)$. Lemma E pairs a split with both ends in $K$ to a split with both ends out, by flipping the two endpoint coins. Such a conflict requires both ends in $O$ with opposite coins. For example, with $u$ originally in $A$ alone and $v$ in $B$ alone, the flipped first copy is $A-u+v$. Forcing $u$ there gives $A+v$, whose selected set contains $v$ since $v\in h(A)$. Thus $u$ is out, and the other copy gives the same conclusion for $v$. This pairing works with the exterior split fixed. [Lemma E](NOTES.md#1-the-edge-lemma-proved)

Count a split when $T(S)$ misses both ends and at least one of the following holds. Identify the edge $e$ with its two-element vertex set for the flip.

- An end is in $D$, or the endpoint coins agree.
- Both coins are available to flip, and $T(S\mathbin{\triangle}e)$ omits at least one end.

Every counted split has both ends out and is outside the image of the pairing. If $u_e$ is their count, then $N s_e\ge l_e=\max(u_e,N-b_u-b_v)$. These bounds hold after averaging over the exterior.

The checker uses three sufficient tests. On a whole cycle it first checks $\sum_v b_v\le kN$. Next, $\sum_{e\subset W}l_e\ge N$ suffices, since all other slacks are nonnegative and $2\mu=n-\sum_e s_e$. Finally, take any odd consecutive interval of $2j+1$ vertices in the window. Tile it by single vertices of cost $b_v$ and adjacent pairs of cost $N-l_e$. Each cost bounds $N$ times the expected number selected on that tile. If a tiling costs at most $jN$, the complementary path has a perfect matching and Lemma E bounds its expected count by $k-j$. On a whole cycle the checker allows wrapping intervals and the entire cycle. The minimum tiling cost for each prefix is the smaller of ending with a singleton or, for length at least two, ending with a pair. This proves the recurrence from the empty prefix of cost zero.

The logged margin is the numerator of a successful test. For the direct test it is $kN-\sum b_v$. Otherwise it is the maximum of $\sum l_e-N$ and $jN$ minus the minimum tiling cost over the odd intervals. A nonnegative margin certifies the desired inequality. A negative margin leaves that window undecided.

## 3. Finite bases and long runs [proved from exact computation]

The existing checks on $C_7,C_9,C_{11}$ certify each Bernstein coefficient on the original box, so they give $\mu\le k$ for every pattern. The counts of generic rule classes are 148, 1,903 and 25,260 respectively. [Seven-cycle certificates, §2](../cmax/NOTES.md) · [Nine- and eleven-cycle certificates, §§7–8](../antihole/NOTES.md)

For $n=13$ and then $n=15$, use the preceding cycle as the induction hypothesis. A zero, a dominant vertex and a strict local weight maximum in $D$ are covered by the earlier reduction. Theorem P3 covers patterns without four consecutive one-copy vertices. Section 1 covers three consecutive double-copy vertices. The remaining masks $D$ are enumerated up to rotations and reflections. For each representative the checker tries **all labelled** edge orientations except the two cyclic monotone words, omitting only those with a strict local maximum in $D$. [Earlier reduction, §5](NOTES.md) · [Theorem P3, §3](OMEGA.md)

| Window | Orientation words before the mask filter | Pattern representatives | Pattern and orientation pairs | Uncertified |
|---|---:|---:|---:|---:|
| $C_{13}$ | 8,190 | 72 | 183,016 | 0 |
| $C_{15}$ | 32,766 | 212 | 1,649,216 | 0 |
| Path of 14 one-copy vertices | 8,192 | 1 | 8,192 | 0 |

The all-one path is a check on the window method. Its smallest margin is $768/16384$. The first two rows give the complete $C_{13}$ and $C_{15}$ bases by induction. [Per-mask margins and witnesses](logs/omega4_census.log)

## 4. Covering every longer cycle [proved from exact computation]

Let $n\ge17$ be odd and assume the coefficient bound on $C_{n-2}$. The reductions in §3 leave full support, no dominant vertex, all strict local weight maxima in $O$, no three consecutive vertices in $D$, and at least four consecutive vertices in $O$. Mark any such four, then add five vertices on each side. In the resulting 14-vertex path the marked vertices have indices $5,6,7,8$ starting at zero.

For the initial window try every assignment of $D$ on the ten other vertices with no three consecutive double-copy vertices. Try both signs on each of the 13 edges, keeping all orientations whose **interior** peaks lie in $O$. A path endpoint can be in $D$ with either incident sign. The certificate uses all splits on each of the resulting 576 masks.

For each pair left undecided on this path, prepend and append one vertex. Try all four ordered choices of their copy counts and all four ordered choices of the two new signs. Apply the same two local filters on the longer path, including the old endpoints which are now interior. Test every resulting 16-vertex path. Then use the following two completions.

- On $C_{17}$ only one vertex is missing from the 16-vertex path. Give it either copy count and try both signs on each of its edges to the old endpoints. Now test the cyclic three-vertex and peak conditions, and apply §2 on the whole cycle.
- For $n\ge19$, prepend and append one vertex again and test the 18-vertex path. Its endpoints can interact through any exterior, including a single common neighbour when $n=19$.

| Window | Distinct orientations | Distinct masks | Pairs tested | Pairs still undecided |
|---|---:|---:|---:|---:|
| Initial 14-vertex path | 8,192 | 576 | 1,843,200 | 924 |
| Extended 16-vertex path | 392 | 111 | 3,214 | 200 |
| Closure on $C_{17}$ | 120 | 13 | 232 | 0 |
| Extended 18-vertex path | 120 | 21 | 360 | 0 |

A fixed global pattern and orientation either passes at the current window or appears in the next row for its cycle size. The unchanged interior, the two new edge signs and the new copy counts specify that extension. The earlier reductions already handle every global pattern excluded by a filter. Thus the two terminal rows cover every remaining pattern on every odd cycle. The shortest induction step above $C_7$ uses $k\ge4$. The final window argument starts at $k=8$ for $C_{17}$ and at $k=9$ for the paths. [Every undecided pair and the extension counts](logs/omega4_census.log)

**Consequence [proved from the coefficient bound and the cited reductions].** For every retention vector on an odd hole, the rank inequality $\sum_v\rho_v\gamma_v^2\le k$ holds first for every generic maximum-weight rule, by Bernstein positivity. Lemma 1d extends the inequality to every rule, including randomized rules, and continuity includes boundary retention probabilities. The edge inequalities already hold. This gives (C) and (C_max) on every odd hole, using the earlier subdivided-box certificate for $C_5$. By restriction to each clique and each odd cycle, the clique value holds for every rule on every h-perfect graph, whose stable-set polytope is defined by these inequalities and nonnegativity. The general-graph inequality in the application to Erdős #530 remains open. [Support-function and five-cycle arguments](../cmax/NOTES.md) · [Restriction and h-perfect graphs, §4](../antihole/NOTES.md)

## 5. Verification

**[Exact computation]** The C++20 checker encodes a set by a vertex mask and an orientation by bit $i$ for $a_i<a_{i+1}$. It enumerates independent sets, admissible availabilities and splits with integer counts. The log gives a minimum-margin witness for each cycle mask and records every pair requiring extension. [Census code](omega4_census.cpp) · [Census log](logs/omega4_census.log)

**[Exact computation]** The independent Python implementation represents an entire family of availabilities as one integer for each vertex. It reconstructs the cyclic mask orbits and their orientation counts, rechecks every recorded base minimum witness, evaluates all 8,192 all-one path orientations, and reconstructs the extension steps from tuples of copy counts and edge signs. It checks the reported negative margins and rescores every 16-, 17- and 18-vertex extension. [Bit-set implementation](omega4_window.py) · [Independent replay](omega4_replay.py) · [Replay log](logs/omega4_replay.log)

**[Computation on actual rules]** The standard-library checker imports the accepted split and flip checkers. It reconstructs all 148 $C_7$ classes, then checks every full-support pattern and every split on those classes, 1,000 random $C_9$ rules, 100 random $C_{11}$ rules and the named $C_{11}$ example of OMEGA §4. The latter reproduces both split sets and $\mu=269/64$. It checks the local score identity, the exterior rule and forced-membership equalities, the missed-vertex alternatives and the pointwise triple bound for every triple and split containing it. For the windows it compares the optimizer and forced-membership envelopes, the flip counts, the interval bounds and the original split sums. A concrete $C_{19}$ example reaches both negative shorter windows, passes at length 18 and checks both possible exterior availabilities against the actual rule. The five-cycle negative control tries the same coefficient bound on all twelve classes. It reports exactly two failing patterns in each of classes 9 and 11, all with $\mu=17/8$, and deliberately exits 1. [Checker](omega4_check.py) · [Actual-rule checks](logs/omega4.log) · [Five-cycle negative control](logs/omega4_c5_negative.log)

From this directory the following command regenerates the four logs. It uses Python's standard library and a C++20 compiler. The driver checks the expected negative-control exit code and diagnostic.

```sh
sh run_all.sh omega4.log omega4_c5_negative.log omega4_census.log omega4_replay.log
```

**[Cited background]** For the Sidon-subset problem itself, Phal and Gemini give an upper coefficient strictly below one. The October sidon-palomar report is the earliest proof of the lower coefficient $2/(3\sqrt3)$ in the supplied literature, improving Bailleul and Riblet's $1/(3\sqrt3)$. Park gives an independent proof. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
