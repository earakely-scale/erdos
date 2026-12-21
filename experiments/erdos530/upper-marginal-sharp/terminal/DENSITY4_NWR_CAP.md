# Eliminating wheel–region overlap on realizable wheel differences

Every wheel–wheel difference has a common upper bound across the pools. Placing the bottom of each wheel–region window one unit above that bound gives **zero overlap and zero worst-case wheel–region load** for every number of pools. On all five greedy layouts measured in [DENSITY4_NWR](DENSITY4_NWR.md), the largest occupied site $M$ stays the same.

## Placement and load [proved on paper]

Use the notation of [DENSITY4_WR, §§1–2](DENSITY4_WR.md). Pool $j$ has its region in $[0,\rho_j]$, its ruler $D_j$ in $[0,S_j]$, and wheel sites $\omega_j+\sigma_j p+d$ with $0\le p<P$ and $d\in D_j$. Write $W_j=\sigma_j(P-1)+S_j$ and $B=\max_j W_j$. Translate only the wheel sites of each pool, setting
$$
\omega'_j=\rho_j+1+\max(B,\rho_j),\qquad
u'_j=\omega'_j+W_j.
$$
Here $u'_j$ is the reserved width. Recompute the separation between host blocks using these widths. The construction uses the rulers and regions and works for every draw of the wheel positions.

Take any positive realizable wheel difference $\delta=\sigma_i\Delta+e$ of pool $i$. Since $\Delta\le P-1$ and $e\le S_i$, we have $\delta\le W_i\le B$. For *every* pool $j$, every allowed position $p$, every $d\in D_j$ and every region site $r$,
$$
\omega'_j+\sigma_j p+d-r\ \ge\ \omega'_j-\rho_j\ \ge\ B+1.
$$
Thus WR's count $c_j(\delta,p)$ is zero at each position. It follows that $C_j(\delta)=0$, the overlap count $\#\{j\ne i:C_j(\delta)>0\}$ is zero, and the sum of the $w$ largest weights in each pool, summed over $j\ne i$, is zero. This also proves the claim for the drawn positions. The full windows can overlap above $B$. Each has empty intersection with the set of realizable differences.

**Compatibility.** The inequality $\omega'_j-\rho_j>\max(W_j,\rho_j)$ gives WR's within-pool separation. Any equal pair sums inside a pool use equally many wheel sites on the two sides. With unequal counts, one wheel already exceeds two region sites, and the least sum of two wheels exceeds the largest sum of one wheel and one region site. In a balanced equality the translation cancels. Region sites, record offsets and wheel differences are preserved, so the non-s-family region count $N(\delta)$ agrees pointwise with its WR value. If the distinct prime steps of [DENSITY4_STEPS](DENSITY4_STEPS.md) are used, its disjointness of s-families carries over by the same argument. For the outer placement, $R'=2\max_j u'_j+1$ and the original Sidon block indices give the separation required by [DENSITY3, Lemma 1](DENSITY3.md).

## Host size [proved on paper]

Let $u_j=1+\rho_j+W_j+\max(\rho_j,W_j)$ be WR's old reserved width. The translated width also depends on the largest span $B$ across pools, so we bound the maximum reserved width directly. Let $H=\max_j u_j$, $H'=\max_j u'_j$. Every shift is between $0$ and $B$. The pool attaining $B$ gives $2B\le H-1$. Also $u_j-1\ge\tfrac32(\rho_j+W_j)$ for every $j$. A pool with positive shift therefore has
$$
u'_j=1+\rho_j+W_j+B\le 1+\tfrac23(H-1)+\tfrac12(H-1).
$$
The other pools have $u'_j=u_j\le H$. Hence $H\le H'\le7H/6$ and $R'\le7R/6$ for $R=2H+1$.

For occupied size, let $a$ be the last (largest) block index. This block contains the largest occupied site in either layout because the stride exceeds every reserved width. Write $M=1+Ra+b$ where $b$ is its largest local site. That site is a wheel site, so $M'=1+R'a+b+(\omega'_{k-1}-\omega_{k-1})\le7M/6+B$. If $k\ge2$, then $a\ge1$ and $M\ge2Ha$, giving $B\le M/(4a)$. In particular
$$
M\le M'\le\left(\tfrac76+\tfrac1{4a}\right)M\le\tfrac{17}{12}M .
$$
For $k=1$ the shift is zero. At fixed $t,V$, the ratio $t/(MV)^{1/3}$ therefore retains at least a fraction $(12/17)^{1/3}$ of its original value at every $k$.

## Five greedy layouts [exact computation]

Use WR's greedy rulers with $L=6$, the ordinary thresholds, $h=3$, $P=9216$ and seed 1. Each pool has $w=T-h=33$ six-site wheels. The ratio uses their constructed row count $t=33k$, $V=216$ and the largest **occupied** site. Arrows run from WR to the translated layout. The final column applies to both layouts. [Reproduction log](density4_nwr_cap.log)

| $k$ | $M$ in WR | $M$ translated | Max overlap | Max worst-case $\Sigma\mathrm{wr}$ | Max $N$ (both) | $t/(MV)^{1/3}$ (both) |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 40,493,568 | 40,493,568 | 1 → 0 | 17 → 0 | 1 | 0.032032980 |
| 4 | 516,550,342 | 516,550,342 | 2 → 0 | 20 → 0 | 2 | 0.027419012 |
| 8 | 5,045,758,469 | 5,045,758,469 | 5 → 0 | 18 → 0 | 2 | 0.025653336 |
| 16 | 35,519,331,299 | 35,519,331,299 | 7 → 0 | 18 → 0 | 3 | 0.026770783 |
| 32 | 306,332,128,210 | 306,332,128,210 | 11 → 0 | 19 → 0 | 2 | 0.026108494 |

In each row, the translated pools fit within the old maximum reserved width and the last wheel has zero shift. These two facts explain the exact equality of the occupied endpoints. The maximum drawn $\Sigma\mathrm{wr}$ falls from 3 to 0 in every row.

Run `python3 -IB density4_nwr_cap.py > density4_nwr_cap.log` in this directory. The script imports the original WR layout, uses STEPS' `host_M` in both layouts, and supplies the translated pools to NWR's original `run(k)`. That routine enumerates 285,680 realizable differences per pool, makes direct region-pair checks for $N$, and, for $k=2,4$, also checks position weights by brute force at seeded differences. The script separately checks the least possible wheel–region difference using position zero and the largest actual region site. Baseline load columns are read from NWR's committed log. A full run took 58.27 seconds and peaked at 116,280 KiB RSS. [Checker](density4_nwr_cap.py)

**[open]** A uniform bound on $N(\delta)$ for growing $k$ and the other load and replay conditions needed for P6 remain open. The computed ratios measure the layouts. Certification of their terminal graphs requires those additional conditions.

For the wider Sidon-subset problem, Phal and Gemini give a strict upper coefficient below 1. Bailleul and Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof found in the offline references of $2/(3\sqrt3)$, a coefficient also proved by Park. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar, research report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
