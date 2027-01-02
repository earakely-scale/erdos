# Can a greedy rule replace a maximum rule in Erdős #530?

**On the full-fibre terminal graphs constructed in Proposition 6 of upper-slope, every maximum rule agrees in marginals with a mixture of greedy orders outside $o(\sqrt M)$ vertices.** Every fixed order is also within $o(\sqrt M)$ of maximum size on every retained set. Section 2 identifies the limiting mean on these graphs.

**On $K_{3,3}$, at homogeneous retention $0<q\le 1/6$, every maximum rule has a larger sum of squared selection probabilities than every fixed-priority greedy rule.** This separates every maximum rule from mixtures of the squared greedy marginals. Section 3 gives the exact transition in $q$ and a construction where the obstruction persists for a maximum rule even when every retained maximal set has maximum size with probability arbitrarily close to one. Sections 4–5 place the $K_{3,3}$ obstruction on integer sites satisfying the terminal packing estimates and the elementary size test for the $1/\sqrt2$ target. In those graphs the best fixed order still loses a positive fraction of $\sqrt{qM}$.

For #530 there is a weaker sufficient condition. The packing argument bounds the *size* of a greedy set. An upper bound on how much larger a maximum set can be after thinning then suffices. Sections 1–2 give that reduction, a graph criterion for it, and the required error scale. The general $(C_{\max})$ remains open. This is attack A, task t-d37687eba8. [Definition of $(C_{\max})$, §9](../NOTES.md)

The benchmark $F(q)$ of §2 is also the sharp random-sample coefficient, with $\beta(q)=\sqrt q\,F(q)$ on the interval scale. Its limit as $q\downarrow0$ gives the unconditional upper bound $v_*<0.63818$ for #530 without the greedy approximation. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../../upper-flat-components/NOTES.md#7-context-and-scope).

## 1. Bounding the loss in size [proved]

Let $X$ retain each vertex of a finite simple graph $G$ independently with probability $0<q<1$. Set $\mu=\mathbb E\alpha(G[X])$. Fix an order $\sigma$ before drawing $X$. Write $I_\sigma(X)$ for its greedy independent set and $g^\sigma_v=\Pr(v\in I_\sigma(X))$. Define

$$
 \delta_q(G)=\mu-\max_\sigma\sum_v g^\sigma_v .
$$

Let $B_\sigma(G)$ count induced three-vertex paths whose centre is earlier than both ends. Put $B(G)=\min_\sigma B_\sigma(G)$. For a graph on $n\ge3$ vertices,

$$
 B_\sigma(G) q^3(1-q)^{n-3}
 \ \le\ \mu-\sum_v g^\sigma_v\ \le\ q^3 B_\sigma(G).                 \tag{1}
$$

For the upper bound, fix $X$ and a maximum independent set $O$ of $G[X]$. Assign each member of $O$ to itself if greedy selected it, and otherwise to the earlier greedy vertex that first blocked it. If $k\ge2$ members are assigned to a greedy vertex $v$, all $k$ are later neighbours of $v$ and are pairwise nonadjacent. Their $\binom{k}{2}$ pairs give distinct retained paths counted by $B_\sigma$ with centre $v$. They pay for the $k-1$ excess assignments. A vertex with zero assignments only reduces $|O|-|I_\sigma(X)|$. Taking expectations charges each path with probability $q^3$. For the lower bound, on the event that $X$ equals any one of the counted triples the loss is exactly one. These events are disjoint. For $n<3$ the loss is zero.

Thus an order is maximum on every retained set exactly when each vertex's later neighbours form a clique. This is a perfect elimination order. For heterogeneous independent retentions $\pi_v$ the same upper bound sums $\pi_v\pi_x\pi_y$ over the counted paths $x,v,y$. The lower bound multiplies each term by $\prod_{u\notin\{v,x,y\}}(1-\pi_u)$.

**Ordinary mixtures.** At any full-support product law, a maximum rule's marginals $p_v$ satisfy $p_v\le\mathbb E_\lambda g^\sigma_v$ for some order mixture precisely when $p$ lies in the convex hull of the greedy marginals of perfect elimination orders. Indeed, summing gives $\mu\le\mathbb E_\lambda\sum_v g^\sigma_v\le\mu$. Equality forces equality at every vertex and zero expected size loss for every order in the support. The lower bound above forces each of those orders to have no counted path. Conversely the convex combination gives equality. In particular, *some* maximum rule admits direct domination exactly when the graph admits a perfect elimination order.

For any $D\subseteq V(G)$, the homogeneous law satisfies

$$
 \delta_q(G)\le \mathbb E\alpha(G[D\cap X])+q^3 B(G-D).
                                                                    \tag{2}
$$

Use a minimizing order for $B(G-D)$ first, followed by $D$. The final greedy set contains the one selected on $G-D$. A maximum set has at most $\alpha(G[D\cap X])$ members in $D$. In particular, if deleting $D$ leaves a graph with a perfect elimination order, the upper bound is at most $\min(q|D|,\alpha(G[D]))$.

## 2. The error that #530 can absorb [proved reduction]

Write $m=\sqrt M$ for a terminal graph on $U\subseteq[M]$. Let $c=q/(2-q)$. For each fixed order, the accepted greedy theorem gives $\sum w_v(g^\sigma_v)^2\le c\,\alpha_w(G)$ for every $w\ge0$. Apply Lemma 2 of upper-push to that rule with $s_v=g^\sigma_v/\sqrt c$. The endpoint and unit weights are both covered, and $s_v\le1$ because $q^2/c=q(2-q)\le1$. With the packing errors $V,D_{\rm pack}$ of that lemma and any window width $b>0$, we obtain

$$
 \mathbb E\alpha(G[X])\le
 \sqrt{c(M+b)\left(1+\frac{|U|+2V+D_{\rm pack}}{b}\right)}
 +\delta_q(G).                                                       \tag{3}
$$

Indeed the square root bounds $\sum_v g^\sigma_v$ for **every** order, so it bounds their maximum. The concentration step still uses the one-site Lipschitz function $\alpha(G[X])$. [Greedy two-copy theorem](../greedy/NOTES.md) · [Packing, window and concentration, Lemma 2 and its application](../../upper-push/NOTES.md)

More precisely, fix $0<q,k<1$ and a target $km$. For its family of terminal graphs let $e(q,k)=\limsup_{M\to\infty}\sup_G\delta_q(G)/m$. Here $|U|=O_k(m)$ and $2V+D_{\rm pack}=o_k(M)$ uniformly. Take $b=\varepsilon M$ in (3), send $M$ to infinity, then $\varepsilon$ to zero. Whenever $k>\sqrt c+e(q,k)$, the accepted concentration and exact host-size argument gives $\limsup_N\ell(N)/\sqrt N\le k/\sqrt q$, where $\ell(N)$ is the minimum guaranteed Sidon subset size among $N$ real points. [Terminal estimates](../../upper-slope/NOTES.md) · [Host-size argument](../../upper-push/NOTES.md)

For any fixed $0<\gamma<k$ one may take the supremum only over graphs with $\min(q|U|,\alpha(G))>(k-\gamma)m$, using zero for an empty family. All other means are already at most $(k-\gamma)m$. The strict margins in both families suffice for the same concentration step. The following conditions may likewise be checked on just these candidate graphs.

Two sufficient conditions spell out the order of limits.

- If $e(q,k)=o(\sqrt q)$ as $q\downarrow0$ for the families at $k=(1/\sqrt2+\eta)\sqrt q$, for each fixed $\eta>0$, the limit bound is **$1/\sqrt2$**. In view of (1) one can test $q^{5/2}\limsup_M\sup_G B(G)/m\to0$ on those families. For example, $B(G)\le |U|\binom{\Delta(G)}2$, so uniform bounds $|U|\le Cm/\sqrt q$ and $\Delta(G)\le h(q)$ with $q h(q)\to0$ suffice. Equation (2) also allows a set of exceptional vertices.
- Let $i(H)$ be the smallest size of a *maximal* independent set of $H$. Every greedy output has at least $i(G[X])$ vertices. If $\mathbb E i(G[X])\ge(1-\epsilon)\mu-o_{q,k}(m)$ uniformly on a terminal family for fixed $q,k$, then (3)'s bound on the greedy mean gives $\limsup_M\sup_G\mu/m\le \sqrt c/(1-\epsilon)$ on that family, for $0\le\epsilon<1$. If this holds on the candidate graphs for each target strictly above that value, the limiting #530 coefficient is at most $1/((1-\epsilon)\sqrt2)$. In particular $\epsilon<1-\sqrt3/2$ suffices to improve $\sqrt{2/3}$. It is enough for $i(G[X])\ge(1-\epsilon)\alpha(G[X])$ with probability $1-o_{q,k}(1)$ uniformly, since $|U|=O_k(m)$.

Requiring $i(G[X])\ge(1-\epsilon)\alpha(G[X])$ for **every** retained set with $\epsilon<1/2$ characterizes disjoint unions of cliques. Indeed, an induced three-vertex path has $i=1$ and $\alpha=2$, and any connected nonclique contains such a path by taking a shortest path between nonadjacent vertices. In a union of cliques every maximal set meets every occupied clique. The argument below gives an exact mixture for every maximum rule in that case.

Well-coveredness before retention gives little control of this size loss. For example, take a complete multipartite graph with $r=s^s$ parts of size $s\ge2$, and $q=1/s$. All maximal sets of the full graph have size $s$. Given the first retained vertex in any fixed order, greedy is committed to its part. The remaining unexamined vertices are independent Bernoulli bits, so $\mathbb E|I_\sigma(X)|\le1+(s-1)q<2$. A whole part survives with probability $1-(1-s^{-s})^r\ge1-e^{-1}$, so $\mu\ge(1-e^{-1})s$. This also excludes a uniform positive size approximation by mixtures of fixed orders on well-covered graphs.

### Application to the full-fibre terminal graphs [proved]

In the actual five-rule outputs of upper-slope, Proposition 6, there are $h=r+1$ nonempty fibres of a Singer set modulo $v=r^2+r+1$. Their sizes $d_j$ are bounded by a fixed $D$. The accepted proof shows that all edges stay inside fibres and

$$
 0\le \alpha(G)-h\le 3(D-1)L^2,\qquad L^2=o(m).
$$

Let $C(X)$ count the occupied fibres. Every maximal independent set of $G[X]$ meets each of them. A maximum set can take at most $\alpha(G[F_j])-1$ extra vertices from any occupied fibre $F_j$. These excesses over all fibres sum to $\alpha(G)-h$, because there are no cross edges. Thus every maximal set, including every greedy output, has size between $C(X)$ and $C(X)+3(D-1)L^2$, pointwise. [Terminal structure and independence bound, Proposition 6](../../upper-slope/NOTES.md)

More generally, suppose deleting $E$ leaves a disjoint union of cliques. For any independent-set rule on $G[X]$ with marginals $p_v$, a mixture of greedy orders dominates $p$ on $G-E$. To prove this, in each occupied clique $K$ keep the rule's chosen vertex if it has one, and otherwise choose any retained vertex. The resulting marginals $y_v\ge p_v$ satisfy $\sum_{v\in A}y_v\le 1-(1-q)^{|A|}$ for every $A\subseteq K$, with equality for $A=K$. For any linear objective sort the vertices by decreasing coefficient. The corresponding priority order attains equality on every prefix. Summation by parts, using the fixed total mass, bounds the objective at $y|_K$ by its value at that order. Finite-dimensional separation expresses $y|_K$ as a mixture of priority vectors. Sample the clique orders before drawing $X$, concatenate them and put $E$ last. The resulting greedy marginals on $G-E$ equal $y$ even when there are edges to $E$. [Clique marginal argument](../greedy/NOTES.md)

In Proposition 6, at most $\alpha(G)-h$ fibres can be noncliques, since each contributes at least one to the excess. They contain at most $3D(D-1)L^2=o(m)$ vertices in all. Take these vertices as $E$. Every maximum rule already chooses one member of every occupied clique outside $E$, so the mixture matches its marginals there exactly, even for ties depending on other fibres. In the general deletion statement Jensen's inequality and the greedy theorem give $\sum_v w_v p_v^2\le c\,\alpha_w(G)+q^2\sum_{v\in E}w_v$ for all $w\ge0$. For the endpoint weights in (3), $w_v\le |U|$, so $|E|=o(m)$ costs $o(M)$ at fixed $q$.

The mean satisfies $\mu=\sum_j[1-(1-q)^{d_j}]+O_D(L^2)$. In Proposition 6 the multiplicities have two consecutive values. Write $d_0=\lim M/v$, $d=\lfloor d_0\rfloor$, $\theta=d_0-d$ and $u_j=1-(1-q)^j$. The fraction of fibres with an extra representative tends to $\theta$, since their average size tends to $d_0$. Using $h\sim\sqrt v$ gives

$$
 \lim_{M\to\infty}\frac{\mu}{m\sqrt q}
 =\frac{(1-\theta)u_d+\theta u_{d+1}}{\sqrt{q d_0}} .
$$

For each fixed $q$, the supremum over these limits is exactly the Singer section benchmark $F(q)=\max_{j\ge1}u_j/\sqrt{qj}$. Indeed the numerator above is at most $F(q)\sqrt q\,[(1-\theta)\sqrt d+\theta\sqrt{d+1}]\le F(q)\sqrt{qd_0}$, and integer multiplicities attain the benchmark. The endpoint $d_0=1$ uses the Singer set itself.

As $q\downarrow0$, $F(q)\to v_*=\max_{s>0}(1-e^{-s})/\sqrt s<2/3<1/\sqrt2$. Set $s=-j\log(1-q)$, giving the prefactor $\sqrt{-\log(1-q)/q}\to1$. Integer choices of $j$ approximate any fixed $s$ on this scale. The maximizing $s$ is the unique positive root of $e^s=1+2s$ by differentiation and strict convexity. It exceeds 1 since $e<3$, and $2\sqrt s/(1+2s)$ decreases for $s\ge1$ from $2/3$. Each fibre multiplicity bound is fixed while taking $M\to\infty$. This identifies the limit of the terminal maximum as well as the occupied-fibre count. [Singer section means, Proposition 3](../../upper-hosts/NOTES.md)

## 3. An exact obstruction for the squared marginals

For a maximum-cardinality rule, ties and independent randomness allowed, let $p_v$ be its selection marginals. The greedy two-copy proof allows a certificate using any probability law $\lambda$ on orders with

$$
 p_v^2\le\mathbb E_{\sigma\sim\lambda}(g^\sigma_v)^2
 \quad\text{for all }v.                                              \tag{4}
$$

The greedy theorem would then give the clique value by multiplying by any $w_v\ge0$ and summing. Ordinary marginal domination implies (4) by Jensen. Even if two independent retained copies use jointly random orders $\sigma,\tau$ chosen before both copies, their product $g^\sigma_v g^\tau_v$ is at most $((g^\sigma_v)^2+(g^\tau_v)^2)/2$. Averaging shows that allowing different orders in this product certificate still leaves (4) necessary. [Dual formulation and the numerical $C_4$ test, §5](../NOTES.md)

**Cardinality test [proved].** Put $S_*=\max_\sigma\sum_v(g^\sigma_v)^2$. Since $\sum p_v=\mu$, Cauchy–Schwarz gives $\sum p_v^2\ge\mu^2/n$. Thus $\mu^2>n S_*$ separates **every** maximum rule from (4), with the single weight vector $\mathbf1$. In fact every point $z_v=\mathbb E_\lambda(g^\sigma_v)^2$ has $\sum_v\sqrt{z_v}\le\sqrt{n S_*}$.

For a vertex-transitive graph this test characterizes the existence of a maximum rule satisfying (4). Randomly relabel any maximum rule by a uniform automorphism, independently of $X$. Each marginal is then $\mu/n$. Relabelling an order attaining $S_*$ in the same way gives $\mathbb E_\lambda(g^\sigma_v)^2=S_*/n$ for every $v$. Thus $\mu^2\le n S_*$ is sufficient, including equality.

**$K_{3,3}$ [exact computation and proved sign test].** Let $z=q/(1-q)$. The maximum size on a retained set is the larger of its two part counts. Summing over the 64 choices gives

$$
 (1+z)^6\mu=6z+21z^2+42z^3+36z^4+18z^5+3z^6 .
$$

Putting one entire part first gives a squared sum of $3q^2(1+(1-q)^6)$. For a direct calculation, number the positions from 1 and let $s_i$ be the side at position $i$. Conditional on its vertex being retained, greedy rejects it exactly when the first earlier retained vertex is on the opposite side. Thus the 20 possible side words have marginals $g_i=q\big(1-q\sum_{j<i:\,s_j\ne s_i}(1-q)^{j-1}\big)$.

To certify optimality for the whole interval, write $P_v^\sigma(z)=\sum_{X:\,v\in I_\sigma(X)}z^{|X|}$. Then $g^\sigma_v=P_v^\sigma(z)/(1+z)^6$. Over all 720 labelled orders the checker verifies, coefficient by coefficient in integers, that the block order maximizes $\sum_v(P_v^\sigma)^2$. Hence $S_*=3q^2(1+(1-q)^6)$. Expanding the gap gives

$$
 (1+z)^{12}(\mu^2-6S_*)=9z^4 P(z),\qquad
 P(z)=3-4z-34z^2-80z^3-94z^4-68z^5-30z^6-8z^7-z^8 .
$$

$P$ decreases strictly on $z\ge0$, with $P(1/5)=10084/390625>0$ and $P(1/4)<0$. For the unique positive root $z_*$ set $q_*=z_*/(1+z_*)\in(1/6,1/5)$. Every maximum rule escapes (4) for $0<q<q_*$, and a randomized maximum rule satisfies (4) for $q_*\le q<1$. At $q=1/6$ the witness is

$$
 \mu=\frac{6353}{7776},\qquad S_*=\frac{62281}{559872},\qquad
 \mu^2-6S_*=\frac{2521}{60466176}>0 .
$$

$K_{3,3}$ is bipartite and perfect, so the clique-cover proof gives the clique inequality itself for every rule on it. [Clique-cover proof](../greedy/NOTES.md)

**Exact loss in size [proved].** On $K_{3,3}$ an alternating order maximizes the greedy mean. Write $u_i$ for the number of vertices on the same side strictly after position $i$, and $r=1-q$. Conditional on position $i$ being the first retained vertex, the expected size is $1+qu_i$. The order-dependent part of the mean is therefore $q^2\sum_i r^{i-1}u_i$. Each side contributes $2,1,0$ in that order. Alternating the sides puts all six numbers in decreasing order and maximizes the sum by rearrangement. For that order the sums of the losses over retained sets of sizes $3,4,5$ are $5,2,2$, respectively. Equivalently, subtract $1-r^6+q^2(2+2r+r^2+r^3)$ from the explicit mean above to get

$$
 \delta_q(K_{3,3})=5q^3r^3+2q^4r^2+2q^5r .
$$

### Maximum rules on well-covered graphs and arbitrary rules [proved]

Let $H$ be any graph on $n$ vertices. For each $v\in V(H)$ add a private clique of $t$ vertices, joined to $v$ and with no other neighbours outside that clique. Call the new graph $H_t$. Each original vertex and its private clique form a block. A maximal independent set meets every block, so $H_t$ is well-covered. At fixed $q$ the event that every private clique has a retained vertex has probability $h_t=[1-(1-q)^t]^n$. On that event every retained maximal set also has size $n$, and **every independent set on the retained originals extends to a maximum set** by filling its empty blocks with private vertices. In particular $\delta_q(H_t)\le n(1-h_t)\to0$.

Take any rule on $H$ with marginals $p_v$. On this event extend its output as above, and otherwise choose any maximum set. The resulting maximum rule on $H_t$ has original marginals $p_v^{(t)}\ge h_t p_v$, since private occupancy is independent of the originals. Give the private vertices weight zero, so $\alpha_w(H_t)=\alpha_w(H)$. It follows that **at each fixed $q$, the clique inequality for every maximum rule on all well-covered graphs is equivalent to the clique inequality for every independent-set rule on all graphs**. Indeed the former implies $h_t^2\sum_v w_vp_v^2\le c\,\alpha_w(H)$ for arbitrarily large $t$; take the limit. The reverse implication is immediate. One may even restrict the well-covered test graphs to those for which the retained graph is well-covered with probability at least $1-\varepsilon$, for any fixed $\varepsilon>0$. The same proof allows heterogeneous retention on the original vertices with the corresponding coordinate constants from §9 of the parent note.

Greedy orders also admit an exact comparison on the original vertices. Fix an order on $H_t$ and reveal the private retention bits. An original vertex is eligible if no private neighbour earlier in the order is retained. Whenever a retained private neighbour precedes its original, the first such neighbour is selected. Thus the original vertices selected by greedy are exactly the greedy choices among eligible originals in their induced order. Put all eligible originals first and append the other originals to form an order on $H$. It is independent of the original retention bits, and its greedy output contains all the original choices on $H_t$. Jensen's inequality now gives, for all $w\ge0$ supported on the originals,

$$
 \max_{\sigma\text{ on }H_t}\sum_{v\in V(H)} w_v(g_v^{\sigma,H_t})^2
 =\max_{\tau\text{ on }H}\sum_{v\in V(H)} w_v(g_v^{\tau,H})^2 .
$$

The reverse inequality follows by placing all originals before all private vertices. For $H=K_{3,3}$ and $q=1/6$, take any maximum rule on the originals and extend it to $H_t$ as above. At $t=100$, exact arithmetic gives $h_t>1-10^{-6}$ and $h_t^2\mu^2>6S_*$. The unit weights on the six originals separate this maximum rule on the 606-vertex graph from every mixture in (4). Both inequalities persist as $t$ increases. In particular the size loss can tend to zero while a prescribed maximum rule still has a strict squared-marginal obstruction. For #530, equation (3) needs only the size estimate.

## 4. A uniform small-retention obstruction [proved]

**Regular graphs.** Suppose $G$ is $d$-regular on $n\ge3$ vertices and has $T$ triangles. Let $b_v$ be the number of earlier neighbours in $\sigma$, $r=1-q$ and

$$
 H=\frac{nd(d-2)}4-2T .
$$

For every order there is a finite bound

$$
 \frac{\mu^2}{n}-\sum_v(g^\sigma_v)^2
 \ \ge\ q^4\left(r^{2n-4}H-(1-r^{2n-4})\sum_v b_v^2\right).          \tag{5}
$$

To see this, write $a=\sum_v g^\sigma_v$. On the singletons both means contribute $nq r^{n-1}$. Multiplying the lower bound of (1) by $(\mu+a)/n$ gives $(\mu^2-a^2)/n\ge2 B_\sigma q^4r^{2n-4}$. Next put $x_v=(q-g^\sigma_v)/q^2$. Conditional on $v$ being present, blocking needs at least one earlier neighbour present. It certainly occurs when exactly one other vertex is present and it is such a neighbour. Thus $r^{n-2}b_v\le x_v\le b_v$. Subtracting the squared mean from the sum of squares gives

$$
 \sum_v(g^\sigma_v)^2-a^2/n
 =q^4\big(\sum_v x_v^2-(\sum_v x_v)^2/n\big)
 \le q^4\big(\sum_v b_v^2-r^{2n-4}nd^2/4\big).
$$

Finally $B_\sigma=\sum_v\binom{d-b_v}{2}-T$. Each triangle is counted once at its earliest vertex. Since $\sum b_v=nd/2$, we have $2B_\sigma+nd^2/4=\sum b_v^2+H$. Substituting proves (5).

For a fixed graph the left side of (5) is $H q^4+O_G(q^5)$ in every order. Indeed (1) gives $\mu-a=B_\sigma q^3+O_G(q^4)$, both means start at $nq+O_G(q^2)$, and $x_v=b_v+O_G(q)$. Thus every triangle-free regular graph of degree at least three has the obstruction for all sufficiently small homogeneous $q$.

For an imperfect well-covered example, take five independent pairs in a cycle and join consecutive pairs completely. Each maximal set consists of two complete pairs. The graph is triangle-free, contains an induced five-cycle, and has $n=10$, $d=4$, $H=2n$. Here $\sum b_v^2\le d\sum b_v=8n$. For $q\le1/128$ we have $r^{16}\ge7/8$, so (5) separates every maximum rule from (4) by at least $3nq^4/4$ on its left side.

**Greedy size under clique substitution [proved].** Replace each vertex $j$ of a graph $H_0$ by a nonempty clique $F_j$ and join whole cliques exactly on edges of $H_0$, giving $G$. Let $O$ be the set of occupied cliques, with independent retentions $\pi_j=1-(1-q)^{|F_j|}$. Then

$$
 \delta_q(G)=\delta_{\boldsymbol\pi}(H_0),
$$

where the right side uses the same best-order size loss at the indicated product law. Pointwise, $\alpha(G[X])=\alpha(H_0[O])$. For any order on $G$, only the first retained vertex in a clique can be selected. If it is blocked, the same earlier neighbour blocks every later member. To couple the two greedy rules, draw one position in each clique independently, with the conditional law of its first retained vertex given occupancy. Independently draw $O$. On occupied cliques the sampled positions have exactly the joint law of the first retained vertices. Sort all the positions to get an order on $H_0$ independent of $O$. Scanning that order on $O$ chooses exactly the cliques selected by greedy on $G$ in this coupling. Conversely, concatenating the cliques in any prescribed order realizes that order on $H_0$. Thus the two best greedy means also agree. [Clique substitution for prescribed rules and squared marginals, §3](../NOTES.md)

**Growing graphs.** Replace each vertex of $K_{3,3}$ by a clique of size $t$, joining whole cliques across the bipartition. Denote the graph by $G_t$. Each maximal set chooses one vertex from each of the three cliques on one side, so has size three. Direct counts give

$$
 n=6t,\quad d=4t-1,\quad T=6\binom t3+18t\binom t2=t(t-1)(10t-2),
 \qquad H/n=2t^2/3+1/12 .
$$

If $tq\le1/192$, Bernoulli's inequality gives $r^{2n-4}\ge1-2nq\ge15/16$. Also $\sum b_v^2\le d\sum b_v=nd^2/2\le8nt^2$. Therefore (5) gives

$$
 \frac{\mu^2}{n}-S_*\ \ge\ \frac{nt^2q^4}{8}.
$$

Since $\mu+\sqrt{n S_*}\le2nq$, taking $q=1/(192t)$ yields

$$
 \mu-\sqrt{nS_*}\ \ge\ \frac{nq}{589824}.
$$

This fraction of the expected number of retained sites is independent of $t$. The proof allows arbitrary interleavings of the clique vertices and arbitrary maximum tie rules. Disjoint copies multiply both sides by the number of copies, since a greedy order restricts to an order in each component and the maximum size adds. Each $G_t$ is perfect. In every induced subgraph both the chromatic number and the clique number are the sum of the largest fibre sizes on the two sides (zero for an empty side).

## 5. Realizing the obstruction with distance packing [proved]

Fix an integer $a\ge8$ and put $\beta=1/a$. For $0<q\le1/192$, let $t=\lfloor1/(192q)\rfloor$ and $T=192t$. Take a cyclic Singer Sidon set modulo $v=r^2+r+1$, where $r$ is a prime power. Keep $h=6a\lfloor(r+1)/(6a)\rfloor$ of its residues, grouped in batches of $6a$. In $[M]$ with $M=Tv$, every residue has $T$ representatives. In each batch use six fibres of $t$ representatives each for a copy of $G_t$. Each of the other fibres forms a separate clique on all $T$ representatives. The cross-fibre edges in the copies of $G_t$ are prescribed. [Full-fibre construction, Proposition 6](../../upper-slope/NOTES.md) · [Singer sets in Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181)

**Distance packing.** An independent seed $S$ meets each fibre at most once. Every nonzero signed residue difference determines its ordered residue pair uniquely. Thus all positive differences within $S$ are distinct, and there is no edge-free additive quadruple. Discard the at most $(T-1)|S|$ cross incidences within individual fibres. For each remaining distance $d>0$, its residue determines the ordered pair of fibres for a difference $+d$. If the lower endpoint belongs to $S$, there is at most one choice for it, which fixes the upper endpoint. The same holds when the upper endpoint belongs to $S$. Thus the cross multiplicity is at most two. At an internal distance both choices already specify the same internal pair, so there is no cross incidence there. This proves the packing hypotheses with $V=0$ and $D_{\rm pack}\le (T-1)h=o(M)$ for fixed $q$ as $r\to\infty$.

**The size test.** There are $|U|=[(1-\beta)T+\beta t]h$ vertices. Every maximal set of the full graph has size $(1-\beta/2)h$, by counting three vertices per copy of $G_t$ and one per separate clique. Since $h/\sqrt v\to1$ and $Tq\to1$ in the respective limits,

$$
 \lim_{q\downarrow0}\lim_{r\to\infty}\frac{q|U|}{\sqrt{qM}}
 =1-\beta+\beta/192,\qquad
 \lim_{q\downarrow0}\lim_{r\to\infty}\frac{\alpha(G)}{\sqrt{qM}}
 =1-\beta/2 .
$$

Both exceed $1/\sqrt2$ for $a\ge8$. These graphs pass the elementary test in §2 for targets in a neighbourhood of that coefficient.

**The loss.** On a disjoint union the losses add, since orders restrict to components and component orders can be concatenated. The separate cliques have zero loss. The $\beta h/6$ copies each have loss $\delta_{1-(1-q)^t}(K_{3,3})$ by clique substitution. With $p_*=1-e^{-1/192}$ this gives the exact limit

$$
 \lim_{q\downarrow0}\lim_{r\to\infty}
 \frac{\delta_q(G)}{\sqrt{qM}}=\frac{\beta}{6}\,\delta_{p_*}(K_{3,3})>0 .
$$

The polynomial in §3 evaluates the right side. Even if the six fibres per copy use all $T$ representatives, the same size-loss identity holds with $p_*=1-e^{-1}$, and both elementary sizes still exceed the target in the limit. For the original copies of thickness $t$, (5) also settles the stronger squared-marginal test. Every global maximum rule must select a maximum set on each copy. The unit weights supported on one copy therefore separate its squared marginals from (4), even if the tie rule uses the retention bits on other components.

**Near-maximum maximal sets after retention.** On the separate cliques every maximal set has exactly the number of occupied fibres. At fixed sufficiently small $q$, the occupancy probability $1-(1-q)^T$ exceeds $1/2$, since it tends to $1-e^{-1}$. By independence, with probability tending to one as $r\to\infty$, at least $(1-\beta)h/2$ separate cliques are occupied. Every maximal set can lose at most the total independence number $\beta h/2$ of the copies. On this event,

$$
 i(G[X])\ge\big(1-\beta/(1-\beta)\big)\alpha(G[X]).
$$

Taking $a$ large makes the relative error as small as desired while maintaining the strict obstruction for each fixed $a$. A separate bound settles the mean on these examples. Every independent set meets each occupied fibre at most once, so $\mu\le h[1-(1-q)^T]$. Its normalized upper bound tends to $1-e^{-1}<1/\sqrt2$. For the family of all graphs actually produced by the five-rule refinement, the uniform retained-size estimate in §2 remains open. The unconditional #530 coefficient supplied by the cited packing argument is $\sqrt{2/3}$. [Upper-push theorem](../../upper-push/NOTES.md)

## Reproduction and sources

Run the following from this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check_reduce.py
~~~

Arithmetic is exact. The general graph and #530 reductions are paper proofs. The checker covers the following cases. [Checker](check_reduce.py) · [Greedy implementation](../greedy/check_greedy.py) · [Singer generator](../../check.py)

- The path charge on all retained subsets of 1,099 labelled graphs on one to five vertices. Label order covers every ordered graph up to relabelling. The checker also verifies the occupied-fibre bounds for 185 partitions into two nonempty fibres with no cross edges, and the degree-four coefficient on regular graphs of orders three through five.
- Both $K_{3,3}$ optima over all 720 orders, the two rational inequalities for the 606-vertex example, and the private-clique priority comparison on all 720 orders and 64 retained sets of two triangles joined by an edge.
- Clique substitution on all 120 orders and 32 retained sets of a four-cycle with one doubled vertex. For the blow-ups of $K_{3,3}$ it checks the counts for $1\le t\le6$, the squared-marginal gap for four orders at $t=2$, and the size loss for an optimal order there.
- Distance packing on all 729 partial transversals of the double lift modulo 31 and both size thresholds and the mean bound from §5 at $r=47$, $a=8$, $q=1/192$.

For #530, Phal and Gemini developed the interval fingerprint and random-host upper-bound argument. On the lower side, Bailleul and Riblet proved $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied sources, followed by Park's independent proof. Literature coverage is limited to the offline copies. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
