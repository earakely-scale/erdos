# The typical representation exponent for the base-five digits $\{0,1,3\}$

Let $D=\{0,1,3\}$, let $F$ be the set of nonnegative integers with every base-five digit in $D$, and let $R(n)=\#\{(x,y)\in F^2:x+y=n\}$. Representations are ordered and zero is allowed. The integer-arithmetic certificate gives the following enclosure for the exponent $\tau=\mathtt{digitLogExponent}\ 5\ D$ of this additive basis.

$$
\boxed{\quad \frac{32296038}{10^8}<\tau<\frac{32297033}{10^8}.\quad}
$$

The Lean-checked bounds on the two tails then imply that the integers $n$ for which
$n^{0.32296038}<R(n)<n^{0.32297033}$ have natural density one.
Target digits 3 and 4 erase the outgoing carry. Conditioning on the most recent such digit gives a series for $\tau$ with an explicit bound on its tail.

## The two carry counts (proved on paper)

Let $F_k$ be the numbers written with $k$ digits in $D$, allowing leading zeros. Put $Q=5^k$ and $P_k(t)=\#\{(x,y)\in F_k^2:x+y=t\}$. For $0\le n<Q$ use the column $v=(A,B)=(P_k(n),P_k(n+Q))$. Each sum of two length-$k$ words is at most $2Q-2$, so these two entries count all pairs with the specified low $k$ target digits. Also $A=R(n)$, since both summands of $n$ lie below $Q$. Every target digit from 0 through 4 is a sum of two digits in $D$ without a carry, so $A\ge1$.

Write $c_s$ for the number of ordered pairs of digits in $D$ summing to $s$. Its values at $s=0,\ldots,6$ are $1,2,1,2,2,0,1$, and it vanishes elsewhere. Appending the **high** target digit $r$ changes $n$ to $n+Qr$. For $\ell=0,1$, splitting each summand into its low block and high digit gives

$$
P_{k+1}(n+Qr+5Q\ell)=A\,c_{r+5\ell}+B\,c_{r+5\ell-1}.
$$

Denote the resulting linear maps by $T_r$. Starting from the empty word $v=(1,0)$, apply them in order from the least significant target digit to the most significant.

| $r$ | $T_r(A,B)$ | Multiplier of $A+B$, with $\theta=A/(A+B)$ |
|---:|---|---|
| 0 | $(A,2B)$ | $2-\theta$ |
| 1 | $(2A+B,A)$ | $1+2\theta$ |
| 2 | $(A+2B,B)$ | $3-2\theta$ |
| 3 | $(2A+B,0)$ | $1+\theta$ |
| 4 | $(2A+2B,0)$ | $2$ |

Either 3 or 4 resets the normalized column to $(1,0)$. For a uniformly chosen next digit, the expected increase in $\log(A+B)$ is the mean of the logarithms of the five multipliers. With natural logarithms and $u=\theta(1-\theta)$, their product and mean log are

$$
P(\theta)=2(2+u)(3+4u),\qquad g(\theta)=\tfrac15\log P(\theta).
$$

Indeed, the factors for 0 and 3 multiply to $2+u$, and those for 1 and 2 multiply to $3+4u$. Since $0\le u\le 1/4$,
$g_-=\log(12)/5\le g(\theta)\le g_+=\log(18)/5$. Both extremes occur for actual finite words. The empty word has $\theta=1$ and reading 1 then 0 gives $(A,B)=(2,2)$.

**Lean-checked connection.** In namespace `ErdosSwarm.Erdos28Windows`, `digitBlockResidueCount_succ` expresses the next total as the sum of the two incoming counts weighted by adjacent cyclic digit-pair counts. Dividing by $A+B$ gives `digitResidueMixture 5 D θ r`, the multiplier in the third column. [Residue-count recurrence](../../../ErdosSwarm/Erdos28StrictAlphabetSize.lean) · [Carry mixture](../../../ErdosSwarm/Erdos28DigitCarryMixture.lean)

## A series indexed by the digits after the last reset

Write $E=\{0,1,2\}$ for the target digits that do not reset every column. For a word $w=(r_1,\ldots,r_j)$ in reading order, let $T_w=T_{r_j}\cdots T_{r_1}$ and let $\theta_w$ be the first coordinate of $T_w(1,0)$ divided by the sum of its coordinates. For the empty word use the identity map. Define

$$
S_m=\sum_{j=0}^{m-1}\frac{2}{5^{j+1}}\sum_{w\in E^j}g(\theta_w),
\qquad \rho=\frac35 .
$$

**Series and error bound (proved on paper).** For every $m\ge0$,

$$
\begin{aligned}
\tau\log 5 &= H := \sum_{j=0}^{\infty}\frac{2}{5^{j+1}}\sum_{w\in E^j}g(\theta_w),\\
S_m+\rho^m g_- &\le H\le S_m+\rho^m g_+ .
\end{aligned}
$$

Choose successive target digits independently and uniformly from 0 through 4. For each $k$, the target formed by the first $k$ digits is uniform on $0,\ldots,5^k-1$. Let $V_k=A_k+B_k$ be the total count, and let $I_k=\mathbb E\log V_{k+1}-\mathbb E\log V_k$. From the table $I_k=\mathbb E g(A_k/V_k)$. If the last reset is followed by a particular $w\in E^j$, with $j<k$, its probability is $2/5^{j+1}$. All earlier digits are unrestricted and the carry fraction at the end is $\theta_w$. A specified word of length $k$ with no reset has probability $5^{-k}$ and starts from the empty-word state. Thus

$$
I_k=S_k+5^{-k}\sum_{w\in E^k}g(\theta_w).
$$

The infinite series converges absolutely because its nonnegative weights at length $j$ sum to $(2/5)\rho^j$. Its tail has total weight $\rho^k$, as does the second term in $I_k$. Consequently $|I_k-H|\le\rho^k(g_+-g_-)$. Telescoping from $V_0=1$ gives $\mathbb E\log V_k/k\to H$.

It remains to recover the **ordinary** representation count. Let $L_k$ be the length of the final run of digits in $E$, possibly the entire word. Immediately before that run, $V=A$, either by a reset or from the empty word. Each step multiplies $V$ by at most 3 and never decreases $A$. Hence

$$
0\le\mathbb E(\log V_k-\log A_k)
 \le \log(3)\,\mathbb E L_k
 =\log(3)\sum_{j=1}^k\rho^j
 \le \tfrac32\log(3).
$$

**Lean-checked limit.** The theorem `sumRep_digitFamily_eq_block_of_lt` identifies $A_k$ with `AdditiveCombinatorics.sumRep (digitFamily 5 D) n` for $n<5^k$. Thus $\mathbb E\log A_k$ is precisely `digitBlockLogMean 5 D k`. The theorem `tendsto_digitBlockLogMean_div` identifies its limit after division by $k\log 5$ with $\tau$. Its hypotheses hold because $5>1$, $D\subseteq\{0,\ldots,4\}$, and $D+D$ contains every target digit. Together with the bound above, this gives $\tau=H/\log 5$. [Finite-block equality](../../../ErdosSwarm/Erdos28DigitPolynomialGrowth.lean) · [Block log mean](../../../ErdosSwarm/Erdos28DigitBlockLogMean.lean) · [Lean exponent and limit](../../../ErdosSwarm/Erdos28DigitLogExponent.lean)

**Lean-checked tails.** For every $0\le a<\tau<b$, the accepted theorems `hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent` and `hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt` give density zero for $R(n)\le n^a$ and $R(n)\ge n^b$, respectively. The complement of their union has density one. Applying this implication with the computationally certified rational endpoints gives the stated density-one result. [Lower-tail theorem](../../../ErdosSwarm/Erdos28DigitLogExponent.lean) · [Upper-tail theorem](../../../ErdosSwarm/Erdos28DigitLogExponentUpper.lean)

## A finite certificate for the exponent

**Tail enclosure (proved on paper).** The geometric tail bound gives an interval of width $\rho^m\log(3/2)/(5\log 5)$ for $\tau$. For the numerical certificate we also use what the last $m$ digits tell us about the earlier carry. Fix $w\in E^m$. Every input column with total one is $\theta(1,0)+(1-\theta)(0,1)$. Both output columns $T_w(1,0)$ and $T_w(0,1)$ have positive total, by the table. Normalizing their combination therefore puts the output fraction between their two endpoint fractions. The minimum of $P$ on this interval is at an endpoint. Its maximum is 18 if the interval contains $1/2$, and otherwise is the larger endpoint value, since $P$ increases with $\theta(1-\theta)$. Call these extrema $P_w^-$ and $P_w^+$.

In the infinite tail, the total weight ending in each specified $w\in E^m$ is
$\sum_{j\ge m}(2/5^{j+1})3^{j-m}=5^{-m}$. Thus the tail lies between
$5^{-m}\sum_{w\in E^m}\log(P_w^-)/5$ and the analogous expression with $P_w^+$. At $m=10$ the calculation uses 29,524 shorter words and 59,049 words of length 10.

**Arithmetic certificate (checked by Python).** The checker removes the common $\log 12$ from the weighted average of $\log P$. For a column $(a,b)$ and $t=(a+b)^2$, it evaluates the rational

$$
\frac{P(\theta)}{12}=\frac{(2t+ab)(3t+4ab)}{6t^2}\in[1,3/2].
$$

It recovers $\log 12=3\log2+\log(3/2)$ and $\log 5=2\log2+\log(5/4)$. For each needed $1\le x\le2$, put $z=(x-1)/(x+1)\le1/3$. Integrating the geometric series for $2/(1-z^2)$ gives $\log x=2\sum_{j\ge0}z^{2j+1}/(2j+1)$. After $t_0=12$ terms the remaining positive sum is at most

$$
\frac{2z^{2t_0+1}}{(2t_0+1)(1-z^2)}
\le \frac{9}{4(2t_0+1)3^{2t_0+1}} < 10^{-12}.
$$

Each retained term is rounded down at scale $10^{12}$. Adding $t_0+1$ units to the integer lower sum covers all rounding and truncation. The code combines the resulting intervals with exact rational weights, divides by the appropriate positive endpoint for $5\log5$, and rounds the final bounds outwards. It also independently enumerates all ordered pairs of digit words through length five and compares the two carry counts and the distribution of the carry fractions at every target. [Checker](check.py) · [Recorded output](check.log)

From this directory, `python3 -B check.py | diff - check.log` reproduces the certificate offline. The exponent series and its tail bound are paper results. The rational enclosure uses the Python certificate, and the general identification with the block limit and its two density consequences use the cited Lean theorems.
