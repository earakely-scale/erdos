# Counting contributing pools with scaled prime slots (Erdős #530, P6ρ)

For the modified slots below, the maximum number $c^*(P)$ of other pools contributing to a wheel difference is the number of smallest foreign primes whose product fits in a position gap. In particular $c^*(P)\le 2t-1$ for $P\le\sigma_{\min}^t$ with the first choice of primes. The second choice uses smaller slots and gives $c^*(P)\le 3t-1$. Both bounds cover **all positions** in $\{0,\ldots,P-1\}$. At $k=96$ both choices reduce the maximum $H$ on the $\Delta=1$ band from 26 to zero.

## Slot rule and cost

Use the six-site rulers of [DENSITY4_PROOF, Lemma 1](DENSITY4_PROOF.md). Write $S_j=\max D_j$, $S=\max_j S_j$, and $E_j=\{y-x:x,y\in D_j\}$. For $i\ne j$, the disjoint positive difference sets give $E_i\cap E_j=\{0\}$. Each $E_j$ lies in $[-S,S]$. Its multiplicity function counts ordered label pairs, so $m_j(0)=6$ and $m_j(e)=1$ for $e\in E_j\setminus\{0\}$.

Fix an integer $d\ge1$. Set $g=2S+1$. Take $q_1<\cdots<q_k$ to be the first $k$ primes satisfying $q^d\ge g$, and set $\sigma_j=gq_j$. The exact slot cost $\sigma_{\max}/(2S+1)$ is $q_k$. In particular the slot cost grows with $k$. For $d=1$, $q_j$ is the original layout B slot and every slot is scaled by $g$. The common factor is the one used in [DENSITY4_NOH6, Theorem 1](DENSITY4_NOH6.md). There, a condition on the chosen positions eliminates every foreign prime divisor. Here positions are unrestricted, and the product of the surviving divisors determines the maximum.

Use the $H$ convention of [DENSITY4_HFREE_K](DENSITY4_HFREE_K.md). A source difference has the form $\delta=\sigma_j\Delta+e$, $e\in E_j$, with $1\le\Delta<P$, or $\Delta=0$ and $e>0$. Pool $i\ne j$ contributes $m_i(r)$ if $\delta=\sigma_i a+r$ for $a\ge1$ and $r\in E_i$. The decomposition is unique since $\sigma_i>2S$. Thus $c$ counts contributing pools and $H$ sums their multiplicities. This definition allows any positive target gap $a$, including gaps larger than $P-1$. Its upper bounds also apply when target positions are restricted.

## Exact maximum [proved on paper]

**Proposition.** For $P\ge2$ and $k\ge1$, put

$$
R(P)=\max\left\{0\le r\le k-1:\prod_{i=1}^{r}q_i<P\right\}.
$$

The empty product is 1. Then $c^*(P)=R(P)$ and $H^*(P)=6R(P)$. Every $\Delta=1$ entry has $c=H=0$.

**Proof.** If pool $i$ contributes, reduction modulo $g$ gives $e\equiv r\pmod g$. Since $|e-r|\le 2S<g$, the offsets are equal. Their common value belongs to $E_i\cap E_j$, so both offsets are zero. In particular, every nonzero source offset, including every same-position difference, has $c=H=0$.

For $e=0$, the source has $\Delta\ge1$, and the remaining equation is $q_j\Delta=q_i a$. Since the two primes are distinct, it has a positive integer solution $a$ exactly when $q_i\mid\Delta$. Consequently

$$
c_j(\sigma_j\Delta)=\#\{i\ne j:q_i\mid\Delta\},\qquad H_j(\sigma_j\Delta)=6c_j(\sigma_j\Delta).
$$

At $\Delta=1$ no prime divides the gap. For general $\Delta$, the product of the contributing primes divides $\Delta$. Their number $r$ is at most $k-1$, and their product is at least $q_1\cdots q_r$. Thus $q_1\cdots q_r\le\Delta<P$. For equality in the maximum take source $j=k$, $e=0$, and $\Delta=q_1\cdots q_{R(P)}$. Positions $0,\Delta$ in the source realize this gap, and precisely the indicated foreign primes divide it. This also covers $R(P)=0$. $\square$

**Corollary.** If $P\le\sigma_{\min}^t$ for an integer $t\ge1$, then

$$
c^*(P)\le \min\{k-1,(d+1)t-1\},\qquad H^*(P)\le 6\min\{k-1,(d+1)t-1\}.
$$

Indeed, $g\le q_1^d$ gives $\sigma_{\min}=gq_1\le q_1^{d+1}$. The strict inequality $q_1^{R(P)}\le q_1\cdots q_{R(P)}<P\le q_1^{(d+1)t}$ proves the claim. For real $t>0$ the same strict inequality gives $c^*(P)\le\lceil(d+1)t\rceil-1$. At $P=1$ every source pair is a same-position pair and $c^*=H^*=0$, covering $t=0$. For a budget expressed using **layout B's** minimum slot $b_1$, the $d=1$ case has $q_1=b_1$. Thus for integers $t\ge1$, $P\le b_1^t$ gives the stronger $c^*(P)\le t-1$ at that same numeric budget.

## Comparison at equal position budgets [exact computation]

Each entry gives $H^*$ in the order **layout B / scaled slots with $d=1$ / scaled slots with $d=2$**. The last column uses the original minimum slot $b_1$ for all three runs. It covers the six square-budget rows recorded by HFREE_K.

| $k$ | $P=4608$ | $P=9216$ | $P=65536$ | $P=204800$ | $P=b_1^2$ |
|---:|---:|---:|---:|---:|---:|
| 8 | 13 / 6 / 12 | 14 / 6 / 12 | 14 / 6 / 18 | 14 / 6 / 18 | 18 / 6 / 18 |
| 16 | 13 / 6 / 12 | 14 / 6 / 12 | 15 / 6 / 12 | 15 / 6 / 18 | 18 / 6 / 18 |
| 24 | 15 / 6 / 12 | 15 / 6 / 12 | 15 / 6 / 12 | 15 / 6 / 18 | 20 / 6 / 18 |
| 32 | 13 / 6 / 12 | 14 / 6 / 12 | 15 / 6 / 12 | 15 / 6 / 18 | 20 / 6 / 18 |
| 48 | 15 / 6 / 6 | 15 / 6 / 12 | 15 / 6 / 12 | 16 / 6 / 12 | 21 / 6 / 18 |
| 64 | 15 / 0 / 6 | 15 / 6 / 12 | 16 / 6 / 12 | 16 / 6 / 12 | 21 / 6 / 18 |
| 96 | 26 / 0 / 6 | 26 / 6 / 6 | 26 / 6 / 12 | 26 / 6 / 12 | — |
| 128 | 16 / 0 / 6 | 16 / 0 / 6 | 16 / 6 / 12 | 16 / 6 / 12 | — |

The slot factor columns give $\sigma_{\max}/(2S+1)$. At $k=128$, changing $d$ from 1 to 2 reduces that factor from 12,347 to 907. At $P=204800$ the maximum then increases from one contributing pool to two.

| $k$ | $S$ | B band $H^*$ | $d=1$ band $H^*$ | $d=2$ band $H^*$ | $d=1$ slot factor | $d=2$ slot factor |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 319 | 7 | 0 | 0 | 677 | 59 |
| 16 | 693 | 7 | 0 | 0 | 1489 | 107 |
| 24 | 1028 | 8 | 0 | 0 | 2243 | 163 |
| 32 | 1350 | 10 | 0 | 0 | 2953 | 211 |
| 48 | 2038 | 15 | 0 | 0 | 4483 | 317 |
| 64 | 2774 | 15 | 0 | 0 | 6101 | 439 |
| 96 | 4175 | 26 | 0 | 0 | 9203 | 659 |
| 128 | 5559 | 16 | 0 | 0 | 12347 | 907 |

**[Open]** The growth of $c^*$ in the original layout B, the cost of controlling all gaps with slots of order $S$, and P6 remain open. [DENSITY4_CSTAR_B](DENSITY4_CSTAR_B.md) computes $c^*$ exactly in layout B and proves that, for fixed integer $t$ and $P\le\sigma_{\min}^t$, some reassignment of the same primes has $c^*=O((t+1)\log k/\log\log k)$, and that some reassignment has band mean $c\le2$, at a cost in $M$ of at most the factor $\sigma_{\max}/\sigma_{\min}$. This result bounds one wheel-pair load in the terminal-host construction. For background on the extremal function, the offline sources include Phal–Gemini's upper bound (Formal Conjectures PR 8984), Bailleul–Riblet's compression argument (arXiv:2605.03181), the October 2026 sidon-palomar report (the earliest proof of the $2/(3\sqrt3)$ lower coefficient located here), and Park's lower bound (doi:10.5281/zenodo.24528338).

## Reproduction

Run the following command in this directory with Python 3 and NumPy. The byte-identical replay used NumPy 1.26.4, took 18.44 seconds wall time, and reached 102,516 KiB peak RSS (GNU time).

~~~sh
python3 -IB density4_cstar.py > replay.log && cmp replay.log density4_cstar.log
~~~

The [script](density4_cstar.py) imports the HFREE and HFREE_K modules. It reads the B full-grid maxima from their accepted logs and recomputes all three band maxima using the upstream band routine and direct decomposition. For each ordered pair of distinct pools, it intersects both offset sets modulo the actual slot gcd. This excludes every nonzero offset at every gap. For the surviving offset pair it enumerates every positive solution of the congruence below the largest logged budget by a strided array update. It checks the maximum on each prefix against the product formula for that particular source, then checks a global maximizing witness with the upstream direct decomposition. At $k=8$ it also compares every entry on a small grid reaching the largest foreign prime with the upstream general congruence solver. The [log](density4_cstar.log) records both slot endpoints and every table row.
