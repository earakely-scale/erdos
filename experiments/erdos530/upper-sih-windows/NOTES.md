# Cyclic windows and Erdős–Turán seeds in the eight-block host

Both seed families from §4 of the Sidon inverse hypothesis (SIH) note are excluded at $3/4$. Put $m=\sqrt M$, $\beta=3/(4\sqrt2)$ and $k=\lceil\beta m\rceil$. With probability $1-\exp(-\Omega(m))$, every cyclic window in the stated period range and every Erdős–Turán window has fewer than $k-4m/25$ retained sites. Counting the retained sites in the parent allows an arbitrary thinning, even one chosen after seeing the entire host. A second argument extends (A5) to all proper rank-two progressions, including maps with repeated labels. The proofs below are on paper. The accompanying Python script checks the constants and finite instances. [SIH and the two seed families](../upper-conditional/NOTES.md)

On $I_M=\{0,\ldots,M-1\}$, the host $A_M$ retains integer site $x$ independently with probability $q(x)=q_{\lfloor8x/M\rfloor}$, where

$$
 100q=(45,38,70,47,38,36,72,54),\qquad
 \tfrac18\sum_i q_i=\tfrac12,\qquad J=\tfrac18\sum_i q_i^2=\tfrac{10709}{40000}.
$$

Sidon sets have distinct unordered pair sums, doubles included. All probability statements concern sufficiently large even $M$.

## 1. Exclusion with $4m/25$ edits

**Theorem 1.** With probability $1-\exp(-\Omega(m))$, simultaneously for every parent $W$ in the following two families,

$$
                   |A_M\cap W|<k-4m/25.
$$

1. $W=I_M\cap\pi_v^{-1}(T)$, where $\pi_v$ is reduction modulo $v$, $2M<v\le32M/9=M/\beta^2$, and $T\subseteq\mathbb Z/v$ is cyclic Sidon with $|T|\ge(1-\eta_M)\sqrt v$, for any given $\eta_M\to0$ with $\eta_M\ge0$.
2. $W=I_M\cap(b\pm D E_p)$, where $p$ is prime, $b\in\mathbb Z$, $D\ge1$ is an integer and $E_p=\{2pj+(j^2\bmod p):0\le j<p\}$. This includes partial windows of a parent longer than the host.

Hence every $k$-point host set has more than $4m/25$ points outside each of these parents. In particular the assertion covers every thinning of every translate or unit dilate of a Singer, Bose–Chowla or Ruzsa template in the indicated periods. Their respective sizes and periods are $(q+1,q^2+q+1)$, $(q,q^2-1)$ and $(p-1,p(p-1))$, so their relative deficits tend uniformly to zero here. [Algebraic families in the host](../upper-conditional/NOTES.md) · [Bailleul–Riblet, Singer covering](https://arxiv.org/abs/2605.03181) · [Park, Ruzsa construction](https://doi.org/10.5281/zenodo.24528338)

**Cyclic windows.** Put $t=v/M$. Use the representatives of $T$ in $I_v$, partitioned into the eight host intervals and the remaining interval of weight zero. Distinct cyclic differences give $|T|\le\sqrt v+1$. The equidistribution part of the accepted weighted window lemma gives the count in each cell of length $l$ as $|T|l/v+o(\sqrt v)$, uniformly in the template and cuts for the given deficit. Consequently

$$
  \mathbb E|A_M\cap W|=\frac{|T|}{v}\left(\frac M2+O(1)\right)+o(m)
         =\frac{m}{2\sqrt t}+o(m)\le \frac{m}{2\sqrt2}+o(m).
$$

The accepted counting lemma gives $\exp(o(m))$ possible near-maximal templates over all these periods, including their translates and unit dilates. Thus the cyclic exclusion uses the existing interval equidistribution and template count. [Upper-hosts, Lemmas 6 and 7 and Theorem 9](../upper-hosts/NOTES.md) · [Phal–Gemini, interval window estimates](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

**Erdős–Turán windows.** The $p$ marks occupy one site apiece in consecutive cells of length $s=2Dp$, whose union is a real interval $H$ of length $sp$. For the positive sign take cells starting at $b+sj$ and for the negative sign reflect the cells along with the marks. In any interval $B$, the count differs from $|B\cap H|/s$ by at most two. Here bars on a real interval denote length. Full cells each contribute one and at most two boundary cells contribute an error. Extend $q$ to be constant on the real eighths of $[0,M)$, and zero elsewhere. Summing the count over those eighths and using Cauchy–Schwarz gives, uniformly in all parameters,

$$
 \begin{aligned}
 \mathbb E|A_M\cap W|
   &=\frac1s\int_H q(x)\,dx+O(1)\\
   &\le \frac{\sqrt{MJ}\sqrt{sp}}s+O(1)
    =\sqrt{\frac{J}{2D}}\,m+O(1).
 \end{aligned}
$$

For the natural placement $M=2p^2$, $b=0$, $D=1$ with positive sign the first line gives $p/2+O(1)$. The same row count bounds $|W|\le\min(p,M/(2Dp)+2)\le m+2$. If $|W|\ge k-4m/25$, it forces both $p=\Omega(m)$ and $Dp=O(m)$. Then $p=O(m)$, and meeting $I_M$ forces $|b|=O(M+Dp^2)=O(M)$. Thus only polynomially many choices could meet the threshold, including all translations, reflections, dilations and clips.

For both families the number of independent retention indicators for each parent is $O(m)$. The rational margins are

$$
 \max(1/8,J/2)<(183/500)^2,\qquad
 (183/500+4/25+1/250)^2<\beta^2=9/32.
$$

For large $M$ each mean is at least $m/250$ below the required count. Hoeffding's inequality costs $\exp(-\Omega(m))$ per parent. The union over $\exp(o(m))$ parents proves the theorem. ∎

## 2. Fibre means on a proper rank-two progression

Let $Q=I_{L_1}\times I_{L_2}$, with positive lengths, and $U=\phi(Q)\subseteq I_M$, where $\phi(z)=x_0+a_1z_1+a_2z_2$ is injective on $Q$. A length of one allows a rank-one domain. Reverse coordinates as needed so $a_i\ge0$, setting $a_i=0$ on singleton axes. A Freiman map $\psi:U\to G$ preserves every equality of two-term sums in $U$, where $G$ is abelian. For Sidon labels $T\subseteq G$, each nonempty fibre $F_t=\{x\in U:\psi(x)=t\}$, $t\in T$, offers one choice. Write

$$
  w(t)=1-\prod_{x\in U:\psi(x)=t}(1-q(x)),\qquad
  \mu=\sum_{t\in T}w(t).
$$

Thus $\mu$ is the expected number of hit fibres. The empty product gives weight zero.

**Theorem 2.** Uniformly in these progressions, groups, maps and templates,

$$
   \mu\le\left(\sqrt{13822219/50000000}+o(1)\right)m<0.52578m
$$

for large $M$. If $|U|<4M/5$ the squared leading coefficient is at most $267/1000$.

**Dense domains.** For $|U|\ge4M/5$ the dense-domain argument of Theorem 2a in the fibre dichotomy applies to any subset of the interval. Briefly, with $H=M-|U|$, every realized physical gap $j$ has a single image increment $D_j$ by the Freiman property. There is an adjacent pair. For $1\le j\le H$, at most $3H$ of the $M-j-1$ possible triples $x,x+j,x+j+1$ meet a hole, so one triple lies in $U$. This gives $D_{j+1}=D_j+D_1$ up to $H+1$. Consecutive points of $U$ have gaps at most $H+1$, and hence $\psi(x)=h+xD_1$ on $U$. Extending to the whole interval can only increase the number of hit target fibres. The accepted full-interval bound gives the stated coefficient. [Dichotomy, Theorem 2a](../upper-fibre-dichotomy/NOTES.md) · [Full-interval bound, Proposition 2](../upper-fibre-pairs/NOTES.md)

**Sparse domains.** Write $d_i=1-q_i$ and $d(x)=1-q(x)$. The accepted rational costs $100c=(25,20,50,26,20,19,52,32)$ satisfy the following inequality for every multiset of block indices $B$, including repeated indices.

$$
       \left(1-\prod_{i\in B}d_i\right)^2\le\sum_{i\in B}c_i.             \tag{1}
$$

For $|U|<4M/5$, omitting at least $M/5$ sites from the full interval saves at least $19M/500$. Therefore $\sum_{x\in U}c_{\lfloor8x/M\rfloor}\le (267/1000)M+O(1)$. [Dichotomy, inequalities (1) and (2)](../upper-fibre-dichotomy/NOTES.md)

In box coordinates the map has the form $\psi(\phi(z))=h+g(z)$, with $g(z)=g_1z_1+g_2z_2$ on $\mathbb Z^2$. Indeed all adjacent pairs along axis $i$ have physical difference $a_i$, hence the same image difference. Sum the increments on a coordinate path. A singleton axis allows $g_i=0$.

Put $\epsilon=M^{-1/16}$, $r_i=\max(1,\lfloor\epsilon L_i\rfloor)$, $R=I_{r_1}\times I_{r_2}$, and $K=g(R)$ as a set of distinct shifts. Write $T'=T\cap\psi(U)$, $n=|T'|$. Distinct nonzero differences give $n(n-1)\le |g(Q-Q)|\le4|Q|\le4M$. If $|K|\le M^{3/4}$, cover $Q-Q$ by at most $(5/\epsilon)^2$ translates of $R$, by dividing each coordinate interval into pieces of length $r_i\ge\epsilon L_i/2$. Their images cover $g(Q-Q)$. Thus $n(n-1)\le25\epsilon^{-2}|K|=O(M^{7/8})$, and $\mu\le n=O(M^{7/16})=o(m)$.

For $|K|>M^{3/4}$, enlarge the coordinate rectangle to $Q^+=Q+R$. Give $u\in Q^+$ the deletion probability

$$
   d'_u=\min_{r\in R:\ u-r\in Q} d(\phi(u-r)).
$$

Let $\widetilde w(z)=1-\prod_{u\in Q^+:h+g(u)=z}d'_u$. For every $r\in R$, translation by $r$ injects the original coordinates into $Q^+$. Each translated entry has deletion probability at most its original one. Consequently $w(t)\le\widetilde w(t+g(r))$ for every label $t$. The products count individual coordinates even if several of them have the same physical position in the expanded rectangle.

Apply (1) to the enlarged entries, using a block attaining the minimum at each entry. There are $O(\epsilon M)$ extra coordinates, since $r_i-1\le\epsilon(L_i-1)$. On $u\in Q$, every predecessor used in the minimum has physical distance at most $\sum_i a_i(r_i-1)\le\epsilon(M-1)$ from $\phi(u)$. If $\phi(u)$ lies farther than this from each of the seven block boundaries, its cost is the original cost. Properness on $Q$ bounds the exceptional original coordinates by $O(\epsilon M+1)$. The costs are bounded, so

$$
           \sum_z\widetilde w(z)^2\le (267/1000)M+O(\epsilon M+1).       \tag{2}
$$

Let $N_z$ count pairs $(t,b)\in T'\times K$ with $t+b=z$. For two distinct shifts a coincidence prescribes a nonzero difference of two labels in $T'$, which has at most one ordered realization. Hence $\sum_z N_z^2\le n|K|+|K|(|K|-1)$. The majorization above and Cauchy–Schwarz give

$$
 |K|\mu\le\sum_z N_z\widetilde w(z),\qquad
 \mu^2\le\left(1+\frac{n-1}{|K|}\right)\sum_z\widetilde w(z)^2.
$$

Here $n=O(m)$ and $|K|>M^{3/4}$. Equation (2) proves the sparse bound with a uniform error, completing the proof. ∎

## 3. Simultaneous exclusion for (A5) on boxes

**Theorem 3.** With probability $1-\exp(-\Omega(m))$, no $k$-point set $S\subseteq A_M$ meets at least $k-m/500$ distinct target fibres of any system of Theorem 2 with either type of template below. The box, map and template may all depend on the host.

- $G$ is finite abelian of order $v\le4M$, and $T$ is Sidon with $|T|\ge(1999/2000)\sqrt v$.
- $G=\mathbb Z$, and $T$ is Sidon in an interval of $v\le4M$ consecutive sites with $|T|\ge(1-10^{-5})\sqrt v$.

**Proof.** Use the covers from the proof of the accepted Theorem 2b. In a group of order $v$ there are $\exp(O(v^{7/16}\log v))$ containers covering all eligible templates. Each comes with a fixed certifying Sidon subset $P$ and at most $(b+o(1))\sqrt v$ other labels, uniformly in the group, where

$$
     a=1999/2000,\qquad b=\frac{a(1-a^2)}{2a^2-1}=\frac{7994001}{7984004000}.
$$

The integer cover at $\tau=10^{-5}$ has $\exp(O_\tau(v^{1/3}(\log v)^{4/3}))$ containers with excess at most $97\tau\sqrt v$ over a certifying Sidon subset. The required number of hits forces $v=\Omega(M)$ in both settings since $|T|(|T|-1)\le2v$. Thus the large-$v$ estimates are uniform over the relevant $v\le4M$. [Finite-group and integer covers, Theorem 2b](../upper-fibre-dichotomy/NOTES.md) · [Cyclic fingerprint proof](../upper-structured-host/NOTES.md) · [Interval cover](../upper-large-deficit/NOTES.md)

The box has $M^{O(1)}$ descriptions by its start, steps and lengths. There are $\exp(O((\log M)^2))$ finite abelian groups up to isomorphism at these orders, by decomposing each into at most $\log_2(4M)$ cyclic factors. There are at most $v^3$ affine label triples $h,g_1,g_2$ per group and box. Keep the maps that are Freiman on $U$.

For integer labels translate the target interval to $I_v$. Even when the slopes are arbitrarily large, the fibres over this interval have polynomially many descriptions per box. For a given map choose an affine basis of the coordinates whose labels lie in $I_v$, with at most three points, and record their labels. The empty set has its own description. On the rational affine span of the recorded coordinates the affine map is determined uniquely. All coordinates with labels in $I_v$ lie in that span, so evaluating there recovers every fibre over $I_v$. There are $O((1+Mv)^3)$ choices. Keep descriptions realized by actual Freiman maps. This also covers the case in which only a line or a single point hits the target interval.

For each description and container $C$, the number $Y_C$ of occupied fibres over $C$ is a sum of at most $|C|=O(m)$ independent indicators. Theorem 2 bounds the contribution of its certifying subset. Each extra label costs at most one. Using $\sqrt v\le2m$ gives

$$
   \mathbb E Y_C/m\le 0.52578+2\max(b,97/100000)+o(1).
$$

The rational check $(0.52578+2\max(b,97/100000)+1/500+1/2000)^2<9/32$ leaves a deviation of at least $m/2000$ for all large $M$. If $S$ meets the stated number of fibres then $Y_C\ge k-m/500$ for a container covering its template. Hoeffding's inequality and a union bound over all $\exp(o(m))$ descriptions and containers prove the result. ∎

For example, $U=\{2pj+r:0\le j,r<p\}\subset I_{2p^2}$ is proper and $2pj+r\mapsto(j,r)\in\mathbb F_p^2$ is Freiman. Two inner-digit sums both lie in $[0,2p-2]$, so equality of physical sums fixes both coordinate sums. The parabola is Sidon for odd $p$, since a pair sum on it gives $j+j'$ and $j^2+j'^2$, hence $jj'$ and the unordered pair of roots. It has exactly $p=\sqrt{|G|}$ points. Its pullback is $E_p$. Here the original common-step description used $p$ rows. Theorem 3 covers the whole box as one description, and also applies to other dense templates and maps with non-singleton fibres. Taking $U=I_M$ and reducing modulo $v$ also covers cyclic windows with the fixed relative deficit $1/2000$ up to $4M$.

Theorems 1 and 3 justify adding their classes to SIH at either $3/4$ or $89/100$. The larger target requires at least as many retained sites or hit fibres for the same edit allowance. The failure probabilities remain exponentially small after conditioning on $|A_M|=M/2$, since that event has probability $\gg M^{-1/2}$ in the accepted fixed-size reduction. The intrinsic free-site estimates in §4, membership in (A2), and the inverse hypothesis for the other seeds remain unresolved here. A broader literature and priority check was unavailable offline. [Conditional reduction, Theorem 1](../upper-conditional/NOTES.md)

## Reproduction

Run from the repository root. The script imports the accepted host constants, fibre costs and algebraic constructions. The construction library uses NumPy. All comparisons in the new checks use integers or rational numbers.

The replay tests 1,324 cyclic windows and 864 Erdős–Turán placements. On 597 box and map cases it checks the shift cover, expanded weights and second-moment inequality for 9,879 template placements in $(\mathbb Z/s)^2$, $s=3,4,5$. Of the 597 cases, 98 have repeated shifts and 30 have repeated physical sites in the expanded rectangle. It also checks the affine-basis encoding on 1,215 integer maps, including maps whose in-range coordinates lie on a line.

```sh
python3 -IB experiments/erdos530/upper-sih-windows/check.py
scripts/check.sh
```
