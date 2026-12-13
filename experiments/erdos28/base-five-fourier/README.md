# Uniform additive Fourier cancellation for the base-five basis in Erdős #28

Let $A$ be the nonnegative integers whose base-five digits belong to
$\{0,1,3\}$. Write $R(n)=\#\{(a,b)\in A^2:a+b=n\}$ for the ordered
representation count and $e(x)=\exp(2\pi i x)$. Every target digit is
a sum of two allowed digits, so $R(n)\ge 1$, including $R(0)=1$.

**Theorem (proved on paper).** Let $f:\mathbb N_{>0}\to G$ be a surjective
completely multiplicative function into a finite abelian group. There are
explicit $C_f>0$ and $0<\delta_f<1$ such that for every nontrivial
character $\chi:G\to\mathbb C^\times$, every real $\theta$, and all
integers $H\ge0,\ N\ge1$,

$$
 \left|\sum_{H\le n<H+N}\chi(f(R(n)))e(\theta n)\right|
       \le C_f N^{1-\delta_f}.                                      \tag{1}
$$

In particular, if $I=[H,H+N)\cap\mathbb Z$, $d\ge1$, $r\in\mathbb Z$
and $g\in G$, then

$$
 \left|\#\{n\in I:n\equiv r\bmod d,\ f(R(n))=g\}
       -\frac{\#\{n\in I:n\equiv r\bmod d\}}{|G|}\right|
 \le \frac{|G|-1}{|G|}\,C_f N^{1-\delta_f}.                       \tag{2}
$$

The error is uniform in the modulus as well as the translate and residue.
Here $N$ is the length of the ambient interval. For each fixed $d$ this
gives relative density $1/|G|$ in every residue class.

**Liouville bound (paper proof with an exact polynomial certificate).**
For $\lambda(n)=(-1)^{\Omega(n)}$, with prime factors counted with
multiplicity, all integers $t,k\ge0$ and every real $\theta$ satisfy

$$
 \left|\sum_{t25^k\le n<(t+1)25^k}\lambda(R(n))e(\theta n)\right|
     \le (45/2)^k.                                                  \tag{3}
$$

At $\theta=0$ the same calculation gives $17^k$. On arbitrary intervals
the bound in (1) for the Liouville sign holds with $C_f=2160/43$ and
$1-\delta_f=\log(45/2)/\log 25$.

## Carry maps and two pairs of words

Read target digits from low to high. For $0\le n<5^k$, the carry pair
$(a,b)$ counts representations by two members of $A\cap[0,5^k)$
of $n$ and $n+5^k$, respectively. The initial state is $(1,0)$.
The first coordinate is $R(n)$, since both summands are nonnegative.
If $c_j$ counts ordered one-digit sums equal to $j$, then the matrix
for appending digit $r$ has rows $(c_r,c_{r-1})$ and
$(c_{5+r},c_{4+r})$. This gives the following Lean-checked table.
[Carry transitions](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean) ·
[Ordered count of a digit word](../../../ErdosSwarm/Erdos28BaseFiveIntervalCounts.lean)

| Digit $r$ | New state $M_r(a,b)$ |
|---|---|
| 0 | $(a,2b)$ |
| 1 | $(2a+b,a)$ |
| 2 | $(a+2b,b)$ |
| 3 | $(2a+b,0)$ |
| 4 | $(2a+2b,0)$ |

For a word $w=(r_0,\ldots,r_{\ell-1})$, its code is
$[w]=\sum_i r_i5^i$ and its matrix is
$M_w=M_{r_{\ell-1}}\cdots M_{r_0}$. Fix $C\ge1$ and set

$$
 L=2\lfloor\log_2(2C-1)\rfloor+4,\qquad Q=5^L .
$$

For every $1\le m\le C$ there is a word of length $L$ with code
$B_m\equiv3\bmod5$ and matrix acting by

$$
                 (a,b)\longmapsto (8m(2a+b),0).                    \tag{4}
$$

For completeness, put $s=2a+b,\ j=\lfloor\log_2(2m-1)\rfloor$ and
$v=2m-1-2^j$. The initial digits $3,1$ give $(2s,s)$.
For each of the $j$ bits of $v$, starting at the low end, read a 2
if the bit is one, then read a 0 in either case. Just before bit $i$
the overflow is $2^i s$. The optional digit adds $2^{i+1}s$ to the
first coordinate. Thus after the bits the state is
$(2(1+v)s,2^j s)$. Digits $0,4$ now yield
$(4(1+v+2^j)s,0)$, giving (4). At most $2j+4\le L$ digits were
used. Pad the high end with zeros, which preserve every $(x,0)$.
The first digit gives the claimed residue. The short-word identity,
the common width, and the padded carry map (4) are Lean-checked.
[Short-word construction](../../../ErdosSwarm/Erdos28BaseFiveShortWord.lean) ·
[Equal-width words](../../../ErdosSwarm/Erdos28BaseFiveRelativeWord.lean)

Two other words of length $L$ have codes 18 and 23. Their first two
digits are $3,3$ and $3,4$, respectively, and their higher digits are
zero. Both send $(a,b)$ to $(2(2a+b),0)$. Thus one pair has identical
matrices and code difference 5. The matrices of $B_1,B_m$ differ by
the factor $m$ and their code difference is a multiple of 5.

## Contraction at every frequency

Write $g_0=|G|$. For $g_0\ge2$, choose the least $C$ with
$f(\{1,\ldots,C\})=G$. Surjectivity gives a finite $C$. In terms of
$L,Q$ from the construction, take

$$
 \begin{aligned}
 D&=\max_{1\le m\le C}|B_m-B_1|/5, &
 \eta&=\frac{4}{g_0^2(1+D)^2}, & \beta&=Q-\eta,\\
 \delta_f&=1-\frac{\log\beta}{\log Q}, &
 C_f&=\frac{2(Q-1)\beta}{\beta-1}.
 \end{aligned}                                                       \tag{5}
$$

In particular $1<\beta<Q$. For the trivial group take $C_f=1$ and
$\delta_f=1/2$. In this case the discrepancy in (2) is zero.

Fix a nontrivial $\chi$, write $\psi=\chi\circ f$, and choose
$m\le C$ with $\psi(m)\ne1$. Each character value has modulus one.
Since the order of $\psi(m)$ divides $g_0$,
$|1-\psi(m)|\ge 2\sin(\pi/g_0)\ge 4/g_0$. The last inequality
follows from concavity of sine on $[0,\pi/2]$.

On the states $p=(a,b)$ with $a\ge1,\ b\ge0$ integers, consider
bounded complex-valued functions $F$ satisfying $F(cp)=\psi(c)F(p)$ for every
positive integer $c$. For $|z|=1$, use the operator

$$
     (T_zF)(p)=\sum_{0\le s<Q}z^s F(M_{w_s}p),
$$

where $w_s$ is the $L$-digit expansion of $s$ with high zero
padding. The five matrices preserve the state space. Linearity of each
matrix implies that $T_zF$ satisfies the same homogeneity.

Put $h=(B_m-B_1)/5\in\mathbb Z$. The triangle inequality and
$|1-w^h|\le |h|\,|1-w|$ for unit $w$ give

$$
 |1-\psi(m)|\le |1-\psi(m)z^{5h}|+|h|\,|1-z^5|.
$$

At least one of the two distances $|1-\psi(m)z^{5h}|$ and $|1-z^5|$
is therefore at least $\rho=4/(g_0(1+D))$. In the first case group
the terms for $B_1,B_m$, using (4) and homogeneity. These codes are
distinct because $m\ne1$ and their matrices differ. In the second
case group the terms for 18 and 23. In either pair, factoring out the
common function value and a unit phase leaves $1+u$ with
$|1-u|\ge\rho$. Since
$2-|1+u|=|1-u|^2/(2+|1+u|)\ge\rho^2/4$, the pair contributes
at most $(2-\eta)\|F\|_\infty$. Bounding the other $Q-2$ terms
individually yields

$$
                         \|T_zF\|_\infty\le\beta\|F\|_\infty.       \tag{6}
$$

For a fixed high part $t\ge0$, let $w$ be its base-five digit word,
taking the empty word at $t=0$. Use the first coordinate to define
$F_t(p)=\psi((M_w p)_1)$.
This function has norm one and satisfies the required homogeneity.
Take $z=e(\theta)$. Expanding the $k$ free low blocks gives the
twisted sum on $[tQ^k,(t+1)Q^k)$ as

$$
  z^{tQ^k}\,(T_z T_{z^Q}\cdots T_{z^{Q^{k-1}}} F_t)(1,0).
$$

Indeed digit block $i$ with code $s_i$ contributes $s_iQ^i$
to the target and its matrix acts after all lower blocks. For $k=0$
the product is the identity. Iterating (6) bounds the modulus by
$\beta^k$ for every $t$ and every $\theta$.

## Translated intervals and congruence classes

Partition $I$ into maximal contained intervals
$[tQ^k,(t+1)Q^k)$. They cover $I$ because each unit interval lies
in a largest contained block. Distinct maximal blocks are disjoint by
nesting. At each scale the parents of maximal blocks cross an endpoint
of $I$, so there are at most two such parents and at most $Q-1$
contained children of each. The largest block has $Q^k\le N$. Hence

$$
 \left|\sum_{n\in I}\psi(R(n))e(\theta n)\right|
 \le 2(Q-1)\sum_{0\le k\le\lfloor\log_Q N\rfloor}\beta^k
 \le C_f N^{\log_Q\beta}.
$$

This proves (1) with the constants in (5).

For (2), expand the residue indicator as
$d^{-1}\sum_{j=0}^{d-1}e(j(n-r)/d)$. Expand the group indicator as
$g_0^{-1}\sum_{\chi}\overline{\chi(g)}\chi(f(R(n)))$. These
orthogonality identities follow by summing geometric series on the cyclic
factors. The trivial character contributes the exact main term in (2).
For each of the other $g_0-1$ characters, (1) bounds all $d$
frequencies uniformly. The factor $1/d$ cancels their number.

## The two-digit Liouville estimate

Apply the same operator with radix 25 and homogeneity $\psi=\lambda$.
For a two-digit code $s=5j+i$, compute $M_jM_i=c_s P_s$, where
$c_s$ is the gcd of its four entries. Words with the same primitive
matrix $P_s$ multiply the same function value by the polynomial
$\sum_{s:P_s=P}\lambda(c_s)z^s$. Sixteen codes are singleton classes.
The other nine split into the following two classes.

| Primitive first row (second row zero) | Signed polynomial |
|---|---|
| $(2,1)$ | $P_4(z)=z^3+z^{13}-z^{18}-z^{23}$ |
| $(1,1)$ | $P_5(z)=-z^4-z^{14}-z^{15}+z^{19}+z^{24}$ |

Each primitive matrix still maps states to states, since its top left
entry is positive. Thus the operator norm on the homogeneous functions
is at most $16+|P_4(z)|+|P_5(z)|$. At $z=1$ the two polynomials
have values 0 and $-1$, giving 17. For every $|z|=1$ we claim

$$
                     120|P_4(z)|^2+88|P_5(z)|^2\le 2145.            \tag{7}
$$

By Cauchy–Schwarz, $(|P_4|+|P_5|)^2\le (1/120+1/88)2145=169/4$.
The norm is at most $16+13/2=45/2$. Iterating at the phases
$z,z^{25},\ldots$ proves (3). The translated-interval argument above
with $Q=25,\ \beta=45/2$ gives the stated constant $2160/43$.

### An exact certificate for the full unit circle

Write $x=\operatorname{Re} z$ and $T_j(x)=\operatorname{Re}(z^j)$
for the Chebyshev polynomials. Pairing opposite differences of exponents
in the two squared moduli gives the right side of (7) minus its left as

$$
 F(x)=1225+176(-T_1+T_4+T_9-T_{11})+416(T_{15}+T_{20}).
$$

Here each $T_j$ is evaluated at $x$. The computed rational certificate
below gives $F(x)\ge 10$ for all $-1\le x\le1$.

Put $u=(x+1)/2$. Expand $F(2u-1)=\sum_i a_i u^i$ using
$T_0=1,\ T_1=x,\ T_{j+1}=2xT_j-T_{j-1}$. Its coefficients in the
degree-20 Bernstein basis $\binom{20}{j}u^j(1-u)^{20-j}$ are

$$
             b_j=\sum_{i=0}^j a_i\binom{j}{i}\big/\binom{20}{i}.
$$

This change of basis follows by expanding
$u^i=u^i(u+(1-u))^{20-i}$. Bisect each interval five times. At each
bisection start with the row of coefficients and average adjacent
entries successively down to a single entry. The leftmost entries
from top to bottom and the rightmost from bottom to top give the
coefficients on the two half intervals, by the binomial theorem.
The table gives the floor of the least coefficient among the four
consecutive dyadic panels in each eighth of $[0,1]$.

| Eighth in increasing $u$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound | 712 | 166 | 1053 | 848 | 938 | 10 | 161 | 346 |

The Bernstein basis functions on each panel are nonnegative and sum to
one. The value of $F$ on each panel is therefore at least its least
coefficient, proving (7). The checker derives the polynomial
from the 25 matrices and reproduces the table using integer and rational
arithmetic. [Exact checker](check.py) · [Recorded output](check.log)

## Verification and scope

The carry transitions and the short-word fold used above have Lean
proofs. Equations (1)–(3) are proved here on paper for this particular
digit basis. The unit-circle inequality uses the displayed finite
certificate. The checker also enumerates all $3^{12}=531441$ ordered
pairs of six-digit summands and compares both carry coordinates for all
$5^6=15625$ targets. It compares the two-digit operator with direct
twisted Liouville sums modulo $X^d-1$ and checks residue-class counts
for $(v_2(R)\bmod2,v_3(R)\bmod3)$ on translated intervals. These finite
tests exercise the word order, the high digits and the additive phases.
External literature checking was unavailable offline.

Run from the repository root with Python 3.10 or later.

~~~sh
python3 -ISB experiments/erdos28/base-five-fourier/check.py > /tmp/erdos28-fourier.log
diff -u experiments/erdos28/base-five-fourier/check.log /tmp/erdos28-fourier.log
scripts/check.sh
~~~
