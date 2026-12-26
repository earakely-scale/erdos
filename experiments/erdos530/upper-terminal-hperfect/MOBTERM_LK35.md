# MOBTERM_LK35: the cap-5 four-set LP is feasible, so no LP certificate gives min Δ = 6

Erdős #530, BOUND P9bw (t-d0f8a5fd16). This note follows up [MOBTERM_LK22](MOBTERM_LK22.md) §3, in the same setting: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $|X|=2473$, $T_4=1600$, LK15's pool of 6,226,269 four-sets, and LK19's 4,639 rows $p$ with excess $e_p$, with $b_v=5-\deg_G(v)$. [Script](mobterm_lk35.py) · [Run log](mobterm_lk35.log) · rational point [X5](mobterm_lk35_X5.txt)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]**, **[open]**.

**Outcome: (a). The four-set LP at cap 5 is feasible [exact computation].** So that LP has no Farkas certificate, and it cannot show $\min\Delta=6$. Route (b) of P9bq (t-75272f94f2) needs integrality or added cuts. Whether $\min\Delta$ is 5 or 6 stays **[open]**.

## 1. The LP [paper proof, from LK22 §3]

The variables are $0\le x_f\le1$ on pool pairs, with $\sum_{f\ni v}x_f\le b_v$ for every site $v$. For every pool four-set $Q$, $0\le q_Q\le\min(1,\sum_{f\subset Q}x_f)$. Every row must satisfy $\sum_{Q\ni p}q_Q\ge e_p$. For 0/1 $x$ (an edge set $S$), $\min(1,\sum_{f\subset Q}x_f)$ is the indicator that $S$ meets $Q$, so this LP relaxes LK22's integer problem. Its best choice of $q$ is $q_Q=\min(1,\sum_{f\subset Q}x_f)$, which is nondecreasing in $x$. So only $x$ needs to be stored.

## 2. The point [exact computation]

`mobterm_lk35_X5.txt` holds $x=X/10^6$ on 4,097 pairs, 2,546 of them at $x=1$. The script rebuilds LK19's system with `mobterm_lk15` and `mobterm_lk19`, both imported unchanged. All of its checks use integer arithmetic, and no solver runs:

- $0<X_f\le10^6$ on pool pairs only, and every site budget holds: $\sum_{f\ni v}X_f\le b_v10^6$. 1,910 sites are saturated, and the point uses 6,235.82 of 7,199 budget units.
- The script recomputes $q_Q=\min(10^6,\sum_{f\subset Q}X_f)$ on all 6,226,269 pool four-sets. **All 4,639 rows hold: $\sum_{Q\ni p}q_Q\ge e_p10^6$.** The least slack is 0, and 7 rows are tight.
- As a by-product, LK19's union-bound rows $Ax\ge e$ also hold.
- $X\ge X_{\mathrm{LK22}}$ coordinatewise. The point differs from LK22's on 47 pairs and is raised by $24.759923$ in total, which equals LK22's total shortfall.

Measured run: 69 s wall, 2.89 GB peak RSS (`/usr/bin/time -v`).

## 3. How the point was found [paper proof of why it works; the search itself is development]

$q_Q$ is nondecreasing in $x$. So raising any $x_f$ never hurts a row: only the box and the site budgets bind. LK22's repair raised $x_p$ on each short row's own pair, and it stalled because both ends of $p$ are saturated. This search raised the other pairs $f\subset Q$ instead. For each short row $p$, it took four-sets $Q\ni p$ with $q_Q<1$, and for each such $Q$ the pairs $f\subset Q$ whose two ends still had spare budget. It raised $x_f$ by $\min(1-q_Q,\text{spare}_u,\text{spare}_v,1-x_f,\text{shortfall}_p)$. One greedy pass fixed all 37 short rows, and an exact re-evaluation then found no short row. The search took about 5 s after a 63 s system build (development script, not part of the check).

## 4. What remains [open]

- Cap 5 itself: is there an integer $S$? The best known integer state has excess 1,536 (P9bq thread). So the gap between the LP (feasible) and the heuristics is wide open.
- Any certificate for $\min\Delta=6$ now has to use more than the four-set LP. Two options are integrality cuts (for example, odd-set or clique cuts on the saturated core) or a finer model, such as one that counts quads killed by several pairs.
