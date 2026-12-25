# MOBTERM_LK19: Δ ≤ 4 is impossible for a no-loaded-pair H ⊇ G[X] on the k = 11 Möbius core

Erdős #530, BOUND P9bd (t-b954239f2b). This note answers [MOBTERM_LK15](MOBTERM_LK15.md) §3 and §4 item 2 for cap 4, and narrows the rest. Setting as in LK15: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $|X|=2473$, with $G[X]$ its 2,583 edges ($\Delta(G[X])=4$) and $T_4(10)=1600$. A pair is *loaded* in $H$ if it lies in $\ge T_4$ additive four-sets on $X$ that contain no $H$-edge. [Script](mobterm_lk19.py) · [Run log](mobterm_lk19.log) · certificate [Y](mobterm_lk19_Y4.txt), [Z](mobterm_lk19_Z4.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Result.** No $H\supseteq G[X]$ with $\Delta(H)\le4$ has every heavy-pair load $<T_4$. LK15's cap-6 graph exists, so **the minimum $\Delta$ is 5 or 6**. Whether it is 5 is **[open]**.

## 1. The covering relaxation [paper proof]

Let $S=H\setminus G[X]$, so $\deg_S(v)\le b_v:=4-\deg_G(v)$. Let $\mathcal P$ be LK15's pool: the 6,226,269 $G[X]$-edge-free four-sets through the 5,490 heavy pairs. Each row is a heavy non-edge $p$ whose pool load $\ell_p$ is $\ge T_4$. There are 4,639 such rows, with excess $e_p=\ell_p-T_4+1$ summing to 729,150. For $p$ to be unloaded in $H$, $S$ must hit at least $e_p$ of the pool four-sets through $p$. Set $A[p,f]=\min(\#\{Q\in\mathcal P: p,f\subset Q\},\,e_p)$ and $A[p,p]=e_p$, which holds since $p\in S$ kills every four-set through $p$. By the union bound, every 0/1 indicator $x$ of a valid $S$ satisfies $\sum_f A[p,f]x_f\ge e_p$. The cap at $e_p$ is harmless for 0/1 vectors. Edges at a vertex with $b_v=0$ cannot be in $S$.

**Farkas step.** Take $Y\ge0$ on rows and $Z\ge0$ on vertices such that $W_f=\sum_pY_pA[p,f]\le Z_u+Z_v$ for every pool pair $f=uv$ with $b_u,b_v>0$. Then
$\sum_pY_pe_p\le\sum_{f\in S}W_f\le\sum_{f\in S}(Z_u+Z_v)=\sum_vZ_v\deg_S(v)\le\sum_vb_vZ_v.$
So $\sum_pY_pe_p>\sum_vb_vZ_v$ rules out every such $S$.

## 2. The certificate [exact computation]

`mobterm_lk19.py` rebuilds the pool with `mobterm_lk15.setup`/`build_pool`, which are imported unchanged, and from it rebuilds $A$ (25,098,264 nonzeros). It then reads integer $Y$ (532 nonzero rows) and $Z$ (2,273 nonzero vertices) and checks everything in integer arithmetic: $W_f\le Z_u+Z_v$ on all 2,270,420 pool pairs whose ends both have $G$-degree $<4$, and $\sum Y_pe_p=58{,}972{,}889{,}255>\sum b_vZ_v=51{,}597{,}829{,}164$ (margin 7,375,060,091). No solver output is trusted. The run takes 55 s, with peak RSS 2.9 GB.

*How it was found (not part of the check):* column generation on the covering LP (minimise total slack), solved with HiGHS-IPM on the 60,000 pool pairs of largest column sum. The first LP had optimal slack 10,398 > 0. Its dual $(y,z)$ was clipped at 0 and scaled by $10^6$. $Z$ was then raised at the endpoint with smaller $b$ on the 211 pool pairs it still violated, which leaves margin 7,375 (scaled).

## 3. Cap 5 [open]

- **The same relaxation does not rule out Δ ≤ 5.** At cap 5 the covering LP on the top 150,000 columns has slack 0 (HiGHS, 507 s, solver output and not certified). *Correction:* that LP had no bound $x\le1$. With the bound, it is still feasible, now checked exactly in [MOBTERM_LK22](MOBTERM_LK22.md) §2, so no certificate of this kind exists for cap 5.
- **Every single row is easy** [exact computation, development script]. For each row, the bound $\sum_v b_v\max_{f\ni v}A[p,f]/2$ is at least 15.5 $e_p$ at cap 5 (5.3 $e_p$ at cap 4). The obstruction is global competition for the degree budget, not a single pair.
- **Heuristics at cap 5 all stall.** LK15's greedy leaves 97 loaded pairs. Degree-penalised greedies leave 87–100. Add/swap local search reaches excess 1,548 with about 85 loaded pairs, and annealing (three runs of 16–25 min) reaches excess ≥ 1,582. In every stalled state, every remaining loaded pair has both ends at degree 5, and about 2,124 vertices are saturated. This is evidence, not proof, that Δ = 6 is the minimum.
- **Remaining statement:** is there $S$ with $\deg_S\le5-\deg_G$ that kills enough four-sets? Settling it needs the exact four-set-level model ($q_Q\le\sum_{f\subset Q}x_f$, about 8M incidences) or a SAT/MILP proof, which is more than one turn's budget. **[open]**

## 4. Meaning for realisability at L=10

[MOBTERM_LK18](MOBTERM_LK18.md) already excludes $X\subseteq U$ on the MOBTERM_LK hosts. This note shows host-independently that any $L=10$ run ending with $X\subseteq U$ must add, inside $X$, edges that raise some vertex to degree $\ge5$.

## Reproduce

```
python3 -IB mobterm_lk19.py > out.log && cmp out.log mobterm_lk19.log
```
(stdout only; time and RSS go to stderr.)
