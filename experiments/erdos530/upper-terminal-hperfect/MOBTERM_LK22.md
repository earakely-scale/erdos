# MOBTERM_LK22: Δ = 5 for a no-loaded-pair H ⊇ G[X]: no union-bound certificate exists; cap 5 still open

Erdős #530, BOUND P9bg (t-d8d3f5fa78). This note follows up [MOBTERM_LK19](MOBTERM_LK19.md) §3, in the same setting: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $|X|=2473$, $G[X]$ with 2,583 edges, $T_4=1600$, LK15's pool of 6,226,269 four-sets, and LK19's covering system ($4{,}639$ rows, excess $e_p$, matrix $A$). [Script](mobterm_lk22.py) · [Run log](mobterm_lk22.log) · rational point [X5](mobterm_lk22_X5.txt)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]** (heuristic or solver, not certified), **[open]**.

**Outcome: (c), partial. Cap 5 is not decided.** This note proves that route (b) cannot work through LK19's relaxation. It corrects LK19 §3, whose cap-5 LP had no upper bound $x\le1$. It then states what remains and gives the measured runs. Whether $\min\Delta=5$ or $6$ stays **[open]**.

## 1. Two reductions [paper proof]

Let $S=H\setminus G[X]$ with $\deg_S(v)\le b_v:=5-\deg_G(v)$. Every $b_v\ge1$, since $\Delta(G[X])=4$.

**Lemma 1 (monotonicity).** If $S$ is valid (no heavy pair has load $\ge T_4$) and $S'\supseteq S$ respects the caps, then $S'$ is valid. Adding an edge only removes four-sets from the edge-free family, so no load goes up. Hence **cap 5 is feasible iff some *maximal* $S$ is valid**: a maximal $S$ is one in which every pool pair $uv\notin S$ has $\deg_S(u)=b_u$ or $\deg_S(v)=b_v$. This is a normal form only, and it does not shrink the search much.

**Lemma 2 (no LK19-type certificate at cap 5).** Suppose $x\in[0,1]^{\text{pool pairs}}$ satisfies $\sum_fA[p,f]x_f\ge e_p$ for every row, $\sum_{f\ni v}x_f\le b_v$, and $x_f=0$ unless both ends have $b>0$. Then no $(Y,Z)\ge0$ satisfies LK19 §1's Farkas conditions with $\sum Y_pe_p>\sum b_vZ_v$. More generally, no $(Y,Z,w)\ge0$ satisfies $W_f\le Z_u+Z_v+w_f$ with $\sum Y_pe_p>\sum b_vZ_v+\sum_f w_f$, which is the dual form with $x\le1$. *Proof:* $\sum_pY_pe_p\le\sum_fW_fx_f\le\sum_f(Z_u+Z_v+w_f)x_f\le\sum_vb_vZ_v+\sum_fw_f$, using $0\le x\le1$ and the degree bounds. ∎

## 2. The feasible point [exact computation]

`mobterm_lk22.py` rebuilds LK19's system with `mobterm_lk15.setup`/`build_pool` and `mobterm_lk19.system`, all imported unchanged. It reads $x=X/10^6$ from `mobterm_lk22_X5.txt` and checks every inequality of Lemma 2 in integer arithmetic:
- $x$ lives on 4,057 pairs, with 2,531 of them at $x=1$ and $\sum x=3093.15199$.
- Every one of the 4,639 rows is met. One row is tight, with slack exactly 0.
- The vertex budget used is $6186.30398$ of $\sum b_v=7199$, and 1,882 sites are saturated.

So **the union-bound LP with $0\le x\le1$ is feasible at cap 5, and no certificate of LK19's kind exists for $\Delta\le5$.** The run takes 63–111 s, with peak RSS 2.9 GB.

*How it was found (not part of the check):* HiGHS-IPM on the bounded LP, over the 150,000 pool pairs of largest column sum (822 s, optimal slack 0). It was scaled by $10^6$ and rounded. The 77 sites over budget by at most $2\cdot10^{-6}$ were trimmed, and 243 rows short by at most $2.8\cdot10^{-4}$ in total were topped up on their largest-coefficient columns with spare budget.

**Correction to LK19 §3.** The cap-5 LP quoted there (slack 0, 507 s) had **no bound $x\le1$**. Its primal put $x_f$ up to 3 on 1,118 pairs, which is meaningless for 0/1 $S$. LK19's conclusion still holds: with the bound, the LP is still feasible, as shown above and now exactly.

## 3. The stronger four-set model [exact computation + evidence]

The exact relaxation counts four-set $Q$ as killed to the extent $q_Q=\min(1,\sum_{f\subset Q}x_f)$, and asks $\sum_{Q\ni p}q_Q\ge e_p$. The script evaluates the point above in this model exactly. **4,602 of the 4,639 rows are met. 37 rows are short, with a total shortfall of 24.759923, against a total excess of 729,150.** So this particular $x$ is $3.4\cdot10^{-5}$ (relative) short of feasibility in the four-set model. That is a statement about this $x$ only: another $x$ might satisfy the four-set LP, or the four-set LP might be infeasible. **Whether the four-set LP is feasible at cap 5 is [open].** A first repair attempt raised $x_p$ on each short row's own pair and made no progress, because those pairs have saturated ends (development run, 40 rounds). **Update: [MOBTERM_LK35](MOBTERM_LK35.md) shows that the four-set LP at cap 5 is feasible [exact computation].**

## 4. What remains [open], with measured runs [evidence]

**Remaining statement.** Is there a maximal 0/1 $S$ (Lemma 1) with $\deg_S\le5-\deg_G$ such that every row $p$ has $\#\{Q\ni p:\ Q\cap S=\emptyset\text{ as pairs}\}<T_4$, i.e. at least $e_p$ pool four-sets through $p$ contain an $S$-pair?

Measured attempts at route (a). All were development scripts on 4 cores and 30 GB, and none found a valid $S$:

| start | method | time | RSS | best excess (Σ over rows of load − T4 + 1) | loaded pairs |
|---|---|---|---|---|---|
| LK15 greedy (cap 5) | add/swap local search | 25 min | not recorded | 1,548 | ≈ 85 |
| LK15 greedy | annealing, 3 runs | 16–25 min each | not recorded | ≥ 1,582 | ≈ 90 |
| LP point §2 rounded at 0.5 (2,961 edges) | add/swap local search | 20 min | not recorded | 2,548 | ≈ 140 |
| LP point §2 rounded at 0.01 (3,068 edges) | add/swap local search | 20 min | not recorded | 2,607 | ≈ 140 |

RSS was not recorded for these development runs (they were not run under `/usr/bin/time -v`). The script's own run (§2–3) peaks at 2.9 GB RSS.

In every stalled state, all remaining loaded pairs have both ends saturated. Rounding the LP point gives *worse* starts than greedy does. The LP spreads mass thinly, while valid integer $S$ must concentrate it. Plausible next steps: a MILP or LNS on the four-set model restricted to the ≈ 85 stalled pairs and their neighbourhoods, or a SAT encoding with cardinality constraints (≈ 8M four-set incidences). Both are beyond one turn.

**Update:** [MOBTERM_LK47](MOBTERM_LK47.md) records cap-5 states with excess 181 and 200; cap 5 stays open.
[MOBTERM_LK48](MOBTERM_LK48.md) reduces cap 5 to a choice of 21 counts and neighbours at 596 sites followed by a binary linear problem. It excludes two boxes around the LK47 counts.

## Reproduce

```
python3 -IB mobterm_lk22.py > out.log && cmp out.log mobterm_lk22.log
```
(stdout only; time and RSS go to stderr.)
