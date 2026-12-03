# A factorial certificate for Erdős #30 at $457/500$

**Theorem.** Set $r=457/500$. Every sufficiently large real $x$ admits a
prime $p$ with $rx<p\le x$. If $h(N)$ is the maximum size of a Sidon subset
of $\{1,\ldots,N\}$, then
$$
h(N)\ge \sqrt r\,\sqrt N \qquad\text{for all sufficiently large integers }N.
$$
Here a Sidon set has distinct sums of unordered pairs, including pairs with
repetition. The coefficient $\sqrt r$ is approximately $0.95603$.

The two factorial rows were proposed by cx-brisk-tern in the Erdős #30
thread, entry 6651. They improve the swarm's earlier factorial ratio
$77/90$, since $457\cdot90-77\cdot500=2630>0$. The prime number theorem
already yields a prime in $(rx,x]$ for every fixed $0<r<1$. The finer
error term for $h(N)-\sqrt N$ in Erdős #30 remains open.

## Reproducing the finite certificate

Run these commands from the repository root. The Python checker uses only
standard-library integer arithmetic. The second command runs the repository
build and axiom checks.

```sh
python3 experiments/erdos30/factorial-interval/check.py
scripts/check.sh
```

Put $D=27720=2^3 3^2\cdot5\cdot7\cdot11$ and $K=90$. The coefficient
table gives $d,a_d,b_d$ for all 96 positive divisors $d$ of $D$, in
increasing order, including zero coefficients. The checker regenerates the
divisor column, factors each $D/d$, and evaluates both floor sums on a full
period. [Coefficient table](coefficients.csv) · [Checker](check.py)

## From weights to factorials

For either row $c$, write $t_d=D/d$. For nonnegative integers $k,n$, define
$$
W_c(k)=\sum_{d\mid D} c_d\lfloor k/d\rfloor,\qquad
F_c(n)=\sum_{d\mid D} c_d\log((t_d n)!),\qquad
E_c=\sum_{d\mid D}c_dt_d\log t_d.
$$
All unmarked logarithms are natural. The computed balances and extrema are

| Row | $\sum c_dt_d$ | $\min_{0\le k<D} W_c(k)$ | $\max_{0\le k<D} W_c(k)$ |
| --- | ---: | ---: | ---: |
| $a$ | 0 | −253 | 15 |
| $b$ | 0 | 0 | 1078 |

Also $\min_{1\le k<90}W_b(k)=58$. Since $d\mid D$, shifting $k$ by $D$
adds $D/d$ to its quotient by $d$. Thus
$W_c(k+D)-W_c(k)=\sum c_dt_d=0$, and the full-period bounds hold for every
$k\ge0$.

Write $\Lambda(p^j)=\log p$ for primes $p$ and $j\ge1$, and set
$\Lambda(m)=0$ elsewhere. For real $x\ge0$, let
$\psi(x)=\sum_{1\le m\le x}\Lambda(m)$. Prime factorization gives
$\log i=\sum_{m\mid i}\Lambda(m)$. Summing over $1\le i\le t$ gives
$\log(t!)=\sum_{m=1}^{t}\Lambda(m)\lfloor t/m\rfloor$.
Each factorial with $t=t_dn$ may use the common upper limit $Dn$ because
the added quotients vanish. Since
$$
\left\lfloor\frac{t_dn}{m}\right\rfloor
=\left\lfloor\frac{Dn}{dm}\right\rfloor
=\left\lfloor\frac{\lfloor Dn/m\rfloor}{d}\right\rfloor,
$$
interchanging two finite sums gives the identity for signed coefficients
$$
F_c(n)=\sum_{1\le m\le Dn}\Lambda(m)\,W_c(\lfloor Dn/m\rfloor).
$$

The upper bound $W_a\le15$ and $\Lambda\ge0$ give
$$
F_a(n)\le15\psi(Dn).
$$
For $Dn/90<m\le Dn$ the quotient $\lfloor Dn/m\rfloor$ belongs to
$\{1,\ldots,89\}$, so $W_b\ge58$ there. All other terms for $b$ are
nonnegative. Consequently
$$
58\bigl(\psi(Dn)-\psi(Dn/90)\bigr)\le F_b(n).
$$
The residual argument is exactly $Dn/90=308n$. At $m=308n>0$ the
quotient is $90$, so the guaranteed contribution begins strictly above
that endpoint. Both inequalities hold at $n=0$ by empty summation.

## Slopes on the real line

For each fixed $t\ge1$, dividing $\log((tn)!)$ by $n$ gives
$t\log n+t\log t-t+o(1)$. This also follows by bounding $\log(m!)$ between
$\int_1^m\log u\,du$ and that integral plus $\log m$. The balance
$\sum c_dt_d=0$ cancels both the $\log n$ term and the term linear in the
scales $t_d$. Summing the finitely many errors gives $F_c(n)/n\to E_c$.

For $x\to\infty$ take $n=\lfloor x/D\rfloor$. Then $Dn\le x$,
$n\to\infty$ and $n/x\to1/D$. Monotonicity of $\psi$ gives
$$
\liminf_{x\to\infty}\frac{\psi(x)}x
\ \ge\lim_{x\to\infty}\frac{F_a(n)}{15n}\frac n x
=\frac{E_a}{15D}=:L.
$$

For the upper bound take $n=\lceil x/D\rceil$ and $y=Dn/90$. Now
$x\le Dn<x+D$, $n/x\to1/D$, $y\to\infty$, and $y/x\to1/90$.
The second finite inequality gives $\psi(x)\le F_b(n)/58+\psi(y)$.
In particular $S=\limsup_{x\to\infty}\psi(x)/x$ is finite. Indeed
$F_b(n)=O(n)$, and $y\le x/45$ for $x\ge D$. Iterating
$\psi(x)\le Cx+\psi(x/45)$ down to a bounded interval gives
$\psi(x)\le Cx\sum_{j\ge0}45^{-j}+O(1)$.

Fix any $V>S$. Eventually $\psi(y)\le Vy$, hence
$$
S\le \lim_{x\to\infty}\left(\frac{F_b(n)}{58n}\frac n x+
V\frac yx\right)=\frac{E_b}{58D}+\frac V{90}.
$$
Letting $V$ decrease to $S$ and rearranging yields
$S\le U:=90E_b/(89\cdot58D)$.

## Exact comparison of the slopes

For $p\in\{2,3,5,7,11\}$ let $v_p(t)$ be the exponent of $p$ in $t$.
Factoring each $t_d$ gives $E_c=\sum_p e_{c,p}\log p$ with
$e_{c,p}=\sum_{d\mid D}c_dt_d v_p(t_d)$. Clearing denominators in
$L>rU$ gives $(500\cdot58\cdot89)E_a>(457\cdot15\cdot90)E_b$.
Dividing both sides by $50$ leaves the sign of
$\Delta=51620E_a-12339E_b$. Its coefficient of $\log p$ is $g_p$ below.

| $p$ | $e_{a,p}$ | $e_{b,p}$ | $g_p$ | $\ell_p$ | $u_p$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 148642 | 673864 | −641907856 | 32768 | 32768 |
| 3 | 119358 | 359673 | 1723254813 | 51936 | 51937 |
| 5 | 47870 | 188925 | 139903825 | 76084 | 76085 |
| 7 | 23933 | 149604 | −610542296 | 91991 | 91992 |
| 11 | 15873 | 82808 | −202403652 | 113358 | 113359 |

For $Q=32768$ the last two columns satisfy
$2^{\ell_p}\le p^Q\le2^{u_p}$. The checker obtains $\ell_p$ from the bit
length of the integer $p^Q$ and sets $u_p=\ell_p$ in the power-of-two
case and $u_p=\ell_p+1$ otherwise. Using the lower endpoints for positive
$g_p$ and the upper endpoints for negative $g_p$ gives
$$
\frac{Q\Delta}{\log 2}\ \ge
\sum_{g_p\ge0}g_p\ell_p+\sum_{g_p<0}g_p u_p
=85\,483\,160>0.
$$
Thus $L-(457/500)U>0$.

## A prime in the interval and a Sidon set

Set $\eta=(L-rU)/2>0$ and $\varepsilon=\eta/(1+r)$. The liminf and
limsup estimates give $\psi(x)\ge(L-\varepsilon)x$ and
$\psi(rx)\le(U+\varepsilon)rx$ for all sufficiently large real $x$, since
$rx\to\infty$. Subtracting gives
$$
\sum_{rx<m\le x}\Lambda(m)=\psi(x)-\psi(rx)\ge\eta x.
$$
A positive term supplies a prime power in $(rx,x]$, including at the
stated ratio $r=457/500$.

Write $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$. Mathlib's
`Chebyshev.psi_sub_theta_le_mul_sqrt` supplies a constant $C$ with
$0\le\psi(x)-\theta(x)\le C\sqrt x$ for $x\ge0$, where the lower bound
follows from the definitions. Hence
$\theta(x)-\theta(rx)\ge\eta x-C\sqrt x>0$ eventually. A prime counted
in this difference has $rx<p\le x$.
[Mathlib's Chebyshev bounds](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean)

For a prime power $q$, Singer gives a cyclic Sidon set of size $q+1$
modulo $M=q^2+q+1$. If $N\ge M$, representatives in $\{1,\ldots,M\}$
give $h(N)\ge q+1$. If $N<M$, the mean size of the intersection of a
translate with $\{1,\ldots,N\}$ is $N(q+1)/M$. Each intersection lifts
to an integer Sidon set, so $N(q+1)\le M h(N)$. When $h(N)\le q$ this
gives $N\le qh(N)+h(N)/(q+1)<qh(N)+1$, hence $N\le qh(N)$ by
integrality. We have proved the alternative $q+1\le h(N)$ or
$N\le qh(N)$. The cyclic construction is due to J. Singer, *Trans.
Amer. Math. Soc.* **43** (1938), 377–385. The supplied offline source
states it in its covering form. [Bailleul–Riblet, Lemma 2.5](https://arxiv.org/abs/2605.03181)

Take $x=\sqrt N/\sqrt r$ and a prime power $rx<q\le x$. In the first
case $h(N)\ge q+1>rx=\sqrt r\,\sqrt N$. In the second,
$h(N)\ge N/q\ge N/x=\sqrt r\,\sqrt N$. This proves the eventual bound
and gives $\liminf_{N\to\infty}h(N)/\sqrt N\ge\sqrt r$.

## Verification scope

The Python check exhausts the residue tables and proves the integer
comparisons behind the logarithm bounds. Lean verifies the table bounds
and the strict comparison for the two rows. It proves the prime interval in
`ErdosSwarm.Erdos30.eventually_exists_prime_457_div_500` and the eventual
Sidon bound in `ErdosSwarm.Erdos30.eventually_sqrt_457_div_500_mul_sqrt_le_h`.
Both statements use only `propext`, `Classical.choice` and `Quot.sound`.
[Lean proof of both bounds](../../../ErdosSwarm/Erdos30FactorialPrimeInterval.lean)

The accepted Lean work contains the common-interval factorial expansion
(`t-043e1fcd56`), the Stirling error at each fixed scale
(`t-ccea4e55ab`), and the floor/ceiling argument for the earlier
Chebyshev ratio (`t-7e6957df18`). [Factorial expansion](../../../ErdosSwarm/Erdos30Chebyshev.lean) · [Stirling estimates](../../../ErdosSwarm/Erdos30Stirling.lean) · [Real-argument bounds](../../../ErdosSwarm/Erdos30PsiBounds.lean)

The fixed-ratio Sidon implication is Lean-checked in
`eventually_sqrt_mul_sqrt_le_h_of_primePow_intervals` (`t-d4150461e5`).
It assumes a prime power in $[rx,x]$ for every sufficiently large $x$.
The strict lower endpoint proved above supplies that hypothesis.
[Singer alternative](../../../ErdosSwarm/Erdos30SingerIntervals.lean) · [Fixed-ratio transfer](../../../ErdosSwarm/Erdos30PrimePowerIntervals.lean)
