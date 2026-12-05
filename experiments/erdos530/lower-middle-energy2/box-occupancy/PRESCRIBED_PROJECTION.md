# Exceptional shifts for a prescribed digit projection

For every integer $s\ge2$ and prime $8^s/2<p\le8^s$, we construct a dense digit sample and a prescribed plane projection $L$ for which $K$ vertical translates of the Sidon parabola have exceptional-shift probability exactly $K/p$. Take any set $D\subseteq\mathbb F_p$ of $K$ offsets and draw **one** uniform shift $z\in\mathbb F_p^2$ for all of them. For $T_d=\{(u,u^2+d):u\in\mathbb F_p\}$, let $M_d(z)$ be the largest cardinality of a strict Sidon subset of the full integer preimage of $z+T_d$. With $n$ the sample size and $c_p=1-\exp(-n/p^2)$, we prove
$$
\left\{z:\exists d\in D,\ \left|M_d(z)/p-c_p\right|\ge\tfrac14\right\}
=\mathbb F_p\times(-D).
$$

## The sample and the map

Bertrand's postulate applied to $8^s/2$ supplies the prime. Set $r=2s+1$, $n=\lfloor p^2\log 2\rfloor$, $Q=\{u^2:u\in\mathbb F_p\}$ and $I=\mathbb F_p\times Q$. Each nonzero square has two square roots, so $J=|I|=p(p+1)/2$. Since $2/3<\log 2<1$ and $p>32$,
$$
J<2p^2/3-1<n<p^2<2J.
$$
The lower bound on $\log 2$ follows from the first term of its positive series below, and the upper bound from integrating $1/t$ on $[1,2]$. Thus we can choose any $E\subset I$ of size $n-J$, with at least one cell doubled.

Write $w_s(x)$ for the $s$ base-eight digits of the least residue of $x$, least significant first. These digits suffice because $x$ has representative less than $p\le 8^s$. For each $(x,y)\in I$ include the row $(w_s(x),w_s(y),0)$, and for each $(x,y)\in E$ also include $(w_s(x),w_s(y),1)$. The resulting sample $X\subseteq\{0,\ldots,7\}^r$ has $n$ distinct rows. It satisfies both original size conditions, since $n/p^2<1$ and
$$
8^r=8(8^s)^2<32p^2\le64n\le(49r+1)n.
$$

Encode each row $v$ as the integer $e(v)=\sum_{i=0}^{r-1}16^iv_i$. On the reduced rows $A=X\bmod p$, use the linear map $L:\mathbb F_p^r\to\mathbb F_p^2$ given by
$$
L(v)=\left(\sum_{i=0}^{s-1}8^iv_i,\ \sum_{i=0}^{s-1}8^iv_{s+i}\right).
$$
This recovers the cell and forgets the last digit, so $L(A)=I$. Two rows above the same cell have identical blocks. The distinct nonzero differences of sample points killed by $L$ are therefore exactly $\pm e_{\rm tag}$, the two signs of the last coordinate vector. Both occur because $E$ is nonempty. The normalized kernel count is $2/(2p)=1/p$. Also $J/p^2=1/2+1/(2p)$. With $\rho=n/p^2$, rounding gives $0\le\log 2-\rho<1/p^2$, hence
$$
0\le\tfrac12-c_p=\int_\rho^{\log 2} e^{-t}\,dt<1/p^2.
$$
Both the occupied fraction and the Poisson center tend to $1/2$ as $s$ grows. The normalization is the one in the simultaneous concentration estimate. [Kernel differences](../../../../ErdosSwarm/Erdos530KernelDifferences.lean) · [Simultaneous concentration](../../../../ErdosSwarm/Erdos530TemplateConcentration.lean)

## The exact integer maximum

Fix $d,z$, put $C=I\cap(z+T_d)$, $H=|C|$, and take the full integer preimage $\{e(v):v\in X,\ L(v\bmod p)\in z+T_d\}$. Then
$$
M_d(z)=H+\mathbf 1_{\{C\cap E\ne\varnothing\}}.
$$
Indeed, every pair of digits sums to at most $14$, so equal integer pair sums give equal digit sums in every coordinate and hence equal sums of image cells. The translated parabola is strict Sidon. After cancelling its translation, the first coordinates of a pair have their sum and sum of squares determined, hence their product since $p$ is odd. They are the two roots, with multiplicity, of a determined monic polynomial. Thus equal integer sums in this preimage use the same unordered pair of cells. Choosing one representative in each cell already gives $H$ Sidon points. This uses the parabola and carry-free box model in the October 2026 sidon-palomar report, the earliest proof of $2/(3\sqrt3)$ among the available offline sources. [October report, Proposition 7.2 and its box corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L819) · [Lean integer-preimage comparison](../../../../ErdosSwarm/Erdos530ParabolaPreimage.lean)

Each doubled cell has integer representatives $v,v+h$, where $h=16^{2s}$. Keep both in any one such cell of $C$ and any one representative from each other cell. For a pair involving two distinct cells, at least one has a unique chosen representative. Cancelling it in a sum equality determines the other summand. For two summands from the special cell, the three unordered sums $2v,2v+h,2v+2h$ are distinct. This proves the claimed gain with repeated summands allowed. Conversely, keeping both representatives in each of two different cells forces the collision $v+(w+h)=(v+h)+w$ between distinct unordered pairs. Every Sidon subset therefore uses at most one extra representative.

## Counting the common shifts

Write $z=(a,t)$ and $b=t+d$. The translated curve has points $(a+u,u^2+b)$, so $H$ counts $u$ with $u^2+b\in Q$. If $b=0$, then $H=p$. If $b\ne0$, the equation $v^2-u^2=b$ has $p-1$ ordered solutions. Each nonzero $v-u$ determines $v+u=b/(v-u)$ and hence determines $u,v$. Counting by $u$ gives
$$
2H=p-1+\#\{u:u^2=-b\}.
$$
The last count is zero or two, giving $H=(p-1)/2$ or $(p+1)/2$. Lean proves this fixed-image count over every finite field of odd characteristic. [Fixed-image formula](../../../../ErdosSwarm/Erdos530SquareStrip.lean)

For $b\ne0$, the integer maximum differs from $H$ by at most one. Therefore
$$
|M_d(z)/p-c_p|\le \frac{3}{2p}+\frac1{p^2}
\le\frac{23}{98}<\frac14 \qquad (p\ge7).
$$
For $b=0$, we have $M_d(z)\ge p$ and $c_p\le1/2$, so the deviation is at least $1/2$. Thus $D$ contains an exceptional offset exactly when $-t\in D$. The $p$ horizontal shifts are free at each of those $K$ heights, giving $pK$ shifts out of $p^2$, including $K=0$. For $D=\mathbb F_p$ the offset $d=-t$ yields an integer Sidon subset of size at least $p$ at **every** shift.

The construction and integer maximum formula are proved here on paper. The sample and $L$ are fixed before drawing $z$. Under uniform sampling of all plane maps, this particular $L$ has probability $p^{-2r}$. Whether the joint deviation probability over a uniform $L$ and a common uniform shift tends to zero for lists of size comparable to $p$ remains open. The Lean theorem for uniform $L$ covers $K=o(p)$. [Lean uniform estimate](../../../../ErdosSwarm/Erdos530TemplateConcentration.lean)

## Exact finite checks

For $s=2$, $p=37$, double the first $n-J$ cells in lexicographic $(x,y)$ order. The positive series $\log 2=2\sum_{j\ge0}1/((2j+1)3^{2j+1})$ has successive term ratio less than $1/9$. Its first three terms give $842/1215$, and its tail is less than $1/6804$. Multiplying both endpoints by $37^2$ places them strictly between $948$ and $949$. Thus the sample has $948$ rows over $703$ cells, of which $245$ are doubled.

| Occupied cells $H$ | Integer maximum $M$ | Number of shifts $(a,b)$ |
|---:|---:|---:|
| 18 | 19 | 666 |
| 19 | 20 | 666 |
| 37 | 38 | 37 |

The offsets $\{0,2,5\}$ give $111$ exceptional shifts out of $1369$. For each translate the checker tests the integer pair sums of a witness for every possible extra cell and verifies the collision for every pair of doubled cells. It bounds $\exp(-n/p^2)$ between its degree-seven and degree-six Taylor polynomials to certify the comparisons with $c_p$ using rational arithmetic. As a separate test at $s=1,p=7$, it searches **every subset** of each integer preimage with repeated summands included. Of the 49 translates, 18 have $M=H$ and 31 have $M=H+1$. All 128 offset sets have the claimed exceptional shifts. [Exact checker](check_prescribed_projection.py)

Run from the repository root with

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_prescribed_projection.py
~~~
