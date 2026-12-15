# The alternating-set inequality on odd cycles

**Theorem D [proved on paper].** Let $H=C_{2k+1}$ with $k\ge3$. Give its edges any strict priority order, followed by its vertices in any strict order. On $Z\subseteq V(H)$, let $f(Z)$ select the first listed structure contained in $Z$, with $f(\varnothing)=\varnothing$. Deleting the last listed edge gives a path

$$
a_0,b_1,a_1,b_2,\ldots,b_k,a_k.
$$

Put $A=\{a_0,\ldots,a_k\}$ and $B=\{b_1,\ldots,b_k\}$. The deleted edge is $a_0a_k$. For arbitrary $I\subseteq V(H)$, put $D=V(H)\setminus I$. For $S\subseteq D$ define

$$
X=I\cup S,\qquad Y=I\cup(D\setminus S),\qquad
P(Z)=\{v:v\in f(Z\cup\{v\})\},\qquad K=P(X)\cap P(Y).
$$

Then $\sum_{S\subseteq D}|K\cap A|\le 2^{|D|}$. Equality holds at $I=V(H)$, where $P(V(H))=f(V(H))$ is the first edge and has one endpoint in $A$. The alternating-set conjecture was proposed in task t-01be93f7eb following entry 41363 of t-920f518374. At $k=2$ a rule attains $9/8$ for the average **[computation, §5]**.

## 1. Conditioning the split swap [proved]

Choose $S$ uniformly. Each vertex outside $I$ goes independently to one copy with probability $1/2$. A vertex of $I$ belongs to both copies. We will fix the assignments of some vertices and use the remaining fair choices.

Let $C\subseteq V(H)$. Fix all assignments outside $C$. Suppose every first-copy input obtained by varying its $C$-vertices has a winner meeting $C$ at most once, and likewise for second-copy inputs. Then

$$
\mathbb E\bigl[|K\cap C|\mid\text{the fixed assignments}\bigr]\le1.
$$

Indeed, a pivot already present in a copy must belong to its winner. Thus $|K\cap C|\le2$. If a common pivot in $C$ is shared, it is the sole member of $C$ selected by either copy. A double therefore consists of $s$ exclusively in $X$ and $t$ exclusively in $Y$, with $s$ and $t$ selected there.

Exchange their assignments. The winner on $X\cup\{t\}$ contains $t$ and excludes $s$, so the same first listed structure remains eligible after removing $s$. The new first copy therefore selects $t$. The new second copy selects $s$ by the same argument. Forcing $s$ into the new first copy gives $X\cup\{t\}$, whose winner excludes $s$, and symmetrically for $t$. Every other member of $C$ is already present in a copy whose winner selects one of $s,t$. Hence the image has zero common $C$-pivots. Its two winners recover the exchanged vertices, so the map is injective. Counting doubles against zeros proves the bound. The exchange takes place entirely in $C$, which preserves every conditioned assignment. This is the swap of Lemma C applied within a fixed family of splits. The unconditional lemma is also Lean-checked as `ErdosSwarm.Erdos530SplitSwap.split_sum_le` in t-5294e7ea2a. [Lemma C, §2](NOTES.md)

## 2. Splits where both copies meet $B$ [proved]

Condition on all $B$-assignments and write $B_X=B\cap X$, $B_Y=B\cap Y$. Orient the copies so $B_X$ contains $b_1$ or $b_k$. This is possible since $X\cup Y=V(H)$. Whenever the first copy contains both $a_0$ and $a_k$, it also contains an earlier path edge through one of them. Every edge that wins in the first copy therefore belongs to the path. For fixed $B_X$, the selected member of $A$, if any, is the first present vertex in the following list $L$.

1. List the $A$-vertices adjacent on the path to $B_X$, in order of their earliest edge to $B_X$.
2. Append the remaining $A$-vertices that precede the first vertex of $B_X$ in the singleton order, in that order.

The first part resolves every input containing a path edge. The second resolves the singleton choice on the other inputs. In particular, $v\in A$ is a first-copy pivot exactly when $v$ occurs in $L$ and none of its predecessors is present in $X$.

Let $E$ be the set of path neighbours of $B_Y$, and put $m=|E|$. Let $T$ be the prefix of $L$ before its first member of $E$, taking all of $L$ if no member occurs. Write $t=|T|$. We claim the conditional estimate

$$
\mathbb E\bigl[|K\cap A|\mid B_X,B_Y\bigr]
\le 2^{-t}+2^{1-m}(1-2^{-t}). \tag{1}
$$

*Members of $E$.* For any of them to be a first-copy pivot, every vertex of $T$ must be absent from $X$. This has probability at most $2^{-t}$, with probability zero if $T$ meets $I$. Conditional on those absences, further fix all assignments outside $E$. The first copy always chooses at most one $A$-vertex. In the second copy, the presence of any $E$-vertex supplies a path edge to $B_Y$, so its winner meets $E$ at most once as well. Section 1 applies within each such family. Averaging gives a contribution at most $2^{-t}$.

*Vertices outside $E$.* If any member of $E$ is in $Y$, forcing $v\in A\setminus E$ there still gives a winning path edge whose $A$-endpoint is in $E$. Thus a common pivot outside $E$ requires all $m$ vertices of $E$ to be absent from $Y$, hence present in $X$. It must belong to $T$, since any member of $E$ on $L$ now blocks every later choice. The $j$-th vertex of $T$ also requires its $j-1$ predecessors to be absent from $X$. These are $m+j-1$ assignments on distinct vertices. Each shared vertex among them makes the event impossible. The total contribution is bounded by

$$
\sum_{j=1}^{t}2^{-(m+j-1)}=2^{1-m}(1-2^{-t}),
$$

which proves (1). Whenever $B_Y\ne\varnothing$, each of its vertices has two distinct path neighbours, so $m\ge2$. The right side of (1) is at most one. If also $t\ge1$, it is at most $3/4$.

## 3. When all of $B$ is in one copy [proved]

If $I\cap B\ne\varnothing$, both copies meet $B$ throughout and §2 proves D. Otherwise the $2^k$ assignments of $B$ have equal probability. Consider first $B_X=B$, $B_Y=\varnothing$. Now every $A$-vertex has a path edge to $B_X$, so $L$ lists all of $A$. Its first vertex $u$ is the $A$-endpoint of the first listed edge of the cycle.

Let $v$ be the later of $a_0,a_k$ in $L$. The set $A\setminus\{v\}$ is independent in the cycle, since its only possible internal edge was $a_0a_k$. Every winner meets this set at most once, so §1 bounds its conditional contribution by one, also after averaging over the assignment of $v$. For $v$ itself to be a first-copy pivot, all its predecessors must be absent from $X$.

| Position of $u$ | Distinct predecessors of $v$ | Conditional excess over one is at most |
| --- | --- | --- |
| Interior of the path | $u$ and the earlier of $a_0,a_k$ | $1/4$ |
| Endpoint of the path | the earlier endpoint | $1/2$ |

For each $b\in B$ nonadjacent to $u$ on the path, consider the assignment $B_Y=\{b\}$, $B_X=B\setminus\{b\}$. The first copy still contains at least one of $b_1,b_k$. It also contains the $B$-endpoint of the first listed edge, so $L$ still begins with $u$. Now $E$ consists of the two neighbours of $b$ and omits $u$. Thus $m=2$ and $t\ge1$. By (1) each such assignment contributes at most $3/4$, a deficit of at least $1/4$.

An interior $u$ has two path neighbours in $B$, leaving $k-2\ge1$ choices for $b$. An endpoint $u$ has one, leaving $k-1\ge2$. In both cases these equal-probability assignments cover the excess in the table. Interchanging $X,Y$ gives the same bound for the other empty-side assignment. The two families used for the deficits are disjoint because the corresponding sets $B_Y$ have sizes $1$ and $k-1$, which differ for $k\ge3$. Every remaining assignment already satisfies the bound in §2. Averaging proves Theorem D.

## 4. Consequence for odd antiholes

**[Proved]** The set $B$ is independent in the cycle, so Lemma C gives $\mathbb E|K\cap B|\le1$. Adding Theorem D gives S7, $\mathbb E|K|\le2$, for every edge-first priority rule on every odd cycle of length at least seven. The earlier S7 submission (t-920f518374, entry 41617, §§2 and 8) obtains the same total bound by a paper argument for $k\ge6$ and exhaustive checks for $k=3,4,5$. Theorem D controls the specified set $A$ for every length in this range.

**[Cited]** Every proper induced subgraph of such a cycle is a linear forest. Lemma C on its two colour classes covers those smaller supports. The two-copy reduction and convexity therefore give the rank inequality $\sum_v(2-\pi_v)p_v^2/\pi_v\le2$ on the complementary odd antihole for every randomized maximum-cardinality rule, when vertices are retained independently with probabilities $\pi_v>0$ and $p_v$ is the selection marginal. A zero-retention vertex contributes zero and may be deleted. [Two-copy reduction and locality, §§0, 4](NOTES.md) · [Marginal hull in “Rank inequality at arbitrary retentions”](S7graphs.md)

**[Proved]** These rules satisfy $(C_{\max})$ on the odd antihole. Write $x_v=(2-\pi_v)p_v^2/\pi_v$. For each independent set $C$ of the cycle, Lemma C and the same reduction give $x(C)\le1$, including after convexification because the sum of the squares on $C$ is convex. To see why these inequalities and $x(V)\le2$ suffice, normalize a nonnegative weight vector $w$ by $w_i+w_{i+1}\le1$ at every cycle edge (indices modulo $2k+1$). The stable sets of the antihole are the empty set, singletons and these pairs.

Every vertex of the normalized weight polytope is either the indicator of a cycle-independent set or the constant vector $1/2$. Indeed, if all edge inequalities are tight, alternating the equalities around the odd cycle forces $w_i=1/2$ throughout. Otherwise the tight edges form paths and isolated vertices. In any component with a fractional coordinate all coordinates are strictly between zero and one. A sufficiently small alternating perturbation in either direction preserves feasibility, so such a point cannot be a vertex. At the integral vertices $w\cdot x\le1$ is the independent-set inequality, and at the constant vector it is the rank inequality. Thus $w\cdot x\le1$ throughout the weight polytope. Rescaling gives $w\cdot x\le\alpha_w(\bar C_{2k+1})$ for every $w\ge0$, which is $(C_{\max})$. [Weighted formulation, §0](../NOTES.md) · [Exact seven-vertex facet check, Lemma 2a](../antihole/NOTES.md)

## 5. Finite checks [computation]

Number the vertices $0,\ldots,n-1$ and write edge $j$ for $\{j,j+1\bmod n\}$. Rotation puts the last edge at $n-1$, making $A$ the even-numbered vertices. This normalization preserves all orders and intersections up to rotation.

On $C_5$ take edge order $(0,3,1,2,4)$, vertex order $(0,2,3,4,1)$, and $I=\varnothing$. For $B_Y=\varnothing,\{1\},\{3\},B$, the raw sums of $|K\cap A|$ over the eight $A$-assignments are respectively $12,6,6,12$. Thus the average is $36/32=9/8$. Enumeration of all edge and vertex orders gives this same maximum.

**[Proved]** When both copies contain an edge, their pivots use only the edge order. If $X$ is edgeless, $Y$ contains an edge since the cycle is odd and $X\cup Y=V$. Of the common $A$-pivots, at most one belongs to $X$, namely its chosen singleton, and every one outside $X$ belongs to $f(Y)$. This gives the vertex-order-free upper bound

$$
\mathbf1_{\{X\cap A\cap P(Y)\ne\varnothing\}}+|(f(Y)\setminus X)\cap A|.
$$

**[Computation]** Maximizing this upper bound over all edge orders up to rotation and all $I$ gives one on $C_7$ and $C_9$, and $19/16$ on $C_5$. On $C_{11},C_{13}$ the checker evaluates the actual pivots at every $I$ for 1,000 and 100 distinct seeded abstract rules, respectively. It checks the priority list, both terms of (1), the swap and its inverse, the endpoint bounds and the $3/4$ bound for singleton $B_Y$. These checks cover every conditional assignment for all 2,880 normalized edge/vertex orders on $C_5$, one seeded vertex order per normalized edge order on $C_7,C_9$, and every sampled rule on $C_{11},C_{13}$. [Standard-library checker](d_check.py) · [Deterministic output](logs/d_check.log)

The log counts oriented conditional families for fixed $B_X,B_Y$ and $I\cap A$. The fields `mixed` and `mono` distinguish whether $B_Y$ is nonempty or empty, `single` counts the singleton families used in §3, and `swaps` counts the individual exchanges checked. The default seed is 53041645.

Run the full checker from this directory with

~~~sh
python3 -B d_check.py
~~~

The full run took 13 minutes 30 seconds on the submitting host. For a short replay of the intermediate inequalities, run `python3 -B d_check.py lemmas`.

The Sidon-set context is Erdős #530. Phal and Gemini proved the strict upper coefficient $1-2^{-1{,}050{,}004}$. Bailleul and Riblet proved a lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied references, and Park also proved this lower coefficient. The bibliography uses the supplied offline sources. **[Cited]** [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
