# DENSITY4_RANDOM_STEPS: the DENSITY4_RANDOM k ≥ 2 replays under the STEPS prime helper steps (Erdős #530, BOUND part P6y)

This note handles item 2 of "What remains" in [DENSITY4_STEPS](DENSITY4_STEPS.md). DENSITY4_STEPS gave pool $j$ the helper step $s_j=$ the least prime $>\max(S_j,B_h)$ not used by pools $0..j-1$ (`density4_steps.new_steps`) and redrew its record region with that step (`density4_steps.restep`). It re-checked only Lemma B1. The within-pool region four-sets depend on $s_j$, so the full DENSITY4_RANDOM replays had not been rerun under the new steps. [DENSITY4_RANDOM_WR](DENSITY4_RANDOM_WR.md) (P6u) reran them under WR's fixed $\omega$ with the **old** steps $s_j=S_j+1$. Here they are rerun with the STEPS steps **and** WR's $\omega$.

## Layout

[density4_random_steps.py](density4_random_steps.py) imports `density4_random`, `density4_wr`, `density4_steps` and `density4_random_wr` unchanged and patches `density4_random.make_host` / `make_pool` at runtime:

- each pool is first drawn by `density4_wr.make_pool_fixed` from `make_host`'s random stream, so the rulers and wheel positions are those of the RANDOM_WR host;
- its step is the STEPS rule, applied in pool order. The script asserts that the steps equal `density4_steps.new_steps(pools)`, are prime and are pairwise distinct;
- its record region is redrawn with that step from `Random("density4_steps:logged L=<L> <table> k=<k>")`, with one target-difference set per host, as `restep` does. Then $\omega_j=\max(\sigma_j(P-1)+S_j,\rho_j)+\rho_j+1$ and width $\omega_j+\sigma_j(P-1)+S_j$ (WR's rule).

At the logged $(h,P)$ the script asserts, pool by pool, that the host equals `density4_steps.restep(density4_wr.layout_logged(...))` in ruler, positions, step, $A_j$, $\rho_j$, $\omega_j$, region, wheel and width. So the replayed layout **is** DENSITY4_STEPS's layout. As a consistency check, the replay's $M$ equals DENSITY4_STEPS's "occupied $M$" (density4_steps.log) in all 7 rows, as integers.

## Verdict

- **[exact computation]** All 7 logged $k\ge2$ rows ($L=6$: $k=2,4,8$; $L=8$: $k=2,4$; $L=10$: $k=2,4$; seed 1, $h=3$, ordinary table) pass **at their logged $P$** under the STEPS steps and WR $\omega$, with every assertion of `density4_random.replay`. That covers:
  - the initial loads: marks exactly $T$, everything else $<T$;
  - the 7 orders (lex, revlex, seeds 1–5), all giving the same $E$, $U$, $t$, edge_free and max end vertex load;
  - the trace (marks only, all 4yes), the components, the edge origins and the wheel certificates;
  - the end loads: $<V$, with edge_free $\le24mL^3$.

  No row needed a search, so $P_{\rm new}=P_{\rm old}$ everywhere and no "steps hh=… P=…" failure line appears in the log.
- **[exact computation]** $t$ is unchanged. $M$ changes by a factor of $0.996086$–$1.175326$. The ratio $t/(MV)^{1/3}$, computed from the integers $t$, $M$ and $V=L^3$, changes by $-5.2425\%$ to $+0.1309\%$ (lower end rounded down, upper end rounded up). The only change above $0.25\%$ is at $L=6$, $k=2$: $0.0414976574\ldots\to0.0393221713\ldots$. There pool 1's step goes $55\to59$, and pool 1 fixes $R$ and holds the largest site, so $M$ scales by pool 1's width ratio $1.1753$ (DENSITY4_STEPS §4). The ratio *rises* in three rows ($L6k8$, $L10k2$, $L10k4$), where $M$ shrinks because the redrawn region is smaller.
- **[exact computation]** Max initial loads change in the region class, the wheel–region class and the two-position wheel class, always far below $T$ ($36$, $64$, $100$ at $L=6,8,10$). Region: $21\to23$ ($L8k4$), $23\to20$ ($L10k2$), $24\to20$ ($L10k4$); max new value $25$ ($L6k8$, unchanged). Wheel–region: $6\to4$, $7\to6$, $6\to7$, $12\to7$, $7\to12$. Two-position wheel: $25\to23$ ($L6k8$), $22\to21$ ($L10k4$). Cross-pool and same-position wheel maxima are identical in all 7 rows. Edge_free changes by at most $240$ ($L6k4$: $17684\to17444$). The max end vertex load changes by at most $5$ ($L6k4$: $130\to125$), always far below $V$.
- **[open]** Nothing beyond these 7 rows is claimed: no other seeds, $k$, $L$ or $P$, and no greedy rulers (DENSITY4_STEPS's greedy $k=8,16$ rows are not RANDOM rows and are not replayed). The final table is still not replayed (as in DENSITY4_RANDOM). The host-size question of DENSITY4_STEPS item 3 is untouched.

## Table [exact computation]

Old = [density4_random_wr.log](density4_random_wr.log) (WR $\omega$, steps $S_j+1$). New = this log (WR $\omega$, STEPS prime steps). Same seed, $h=3$ and $P$. Ratios are computed from the integers (the log prints 6 decimals). Max initial loads are listed as old → new, in the order cross-pool / region / wheel–region / wheel same position / wheel two positions.

| L | k | P | steps new | t | M old | M new | M new/old | ratio old | ratio new | max initial loads old → new | edge_free | max end load (V) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 4608 | 37, 59 | 66 | 18625473 | 21890999 | 1.175326 | 0.041498 | 0.039322 | 3/20/6/35/23 → 3/20/4/35/23 | 10939 → 10878 | 159 → 159 (216) |
| 6 | 4 | 9216 | 37, 53, 107, 199 | 132 | 667228418 | 671838860 | 1.006910 | 0.025177 | 0.025119 | 3/23/7/35/21 → 3/23/6/35/21 | 17684 → 17444 | 130 → 125 (216) |
| 6 | 8 | 9216 | 37, 79, 101, 167, 233, 241, 311, 313 | 264 | 4944845678 | 4925490672 | 0.996086 | 0.025827 | 0.025860 | 3/25/13/35/25 → 3/25/13/35/23 | 36719 → 36825 | 153 → 151 (216) |
| 8 | 2 | 65536 | 37, 59 | 122 | 167880600 | 168116770 | 1.001407 | 0.027644 | 0.027631 | 2/19/6/63/17 → 2/19/7/63/17 | 23528 → 23513 | 193 → 193 (512) |
| 8 | 4 | 32768 | 37, 71, 109, 191 | 244 | 1806947171 | 1815012719 | 1.004464 | 0.025041 | 0.025004 | 3/21/7/63/21 → 3/23/7/63/21 | 54372 → 54534 | 233 → 236 (512) |
| 10 | 2 | 51200 | 37, 59 | 194 | 139786132 | 139696581 | 0.999359 | 0.037381 | 0.037389 | 3/23/12/99/21 → 3/20/7/99/21 | 75896 → 75739 | 362 → 365 (1000) |
| 10 | 4 | 204800 | 37, 59, 127, 181 | 388 | 10309480060 | 10279357282 | 0.997078 | 0.017827 | 0.017845 | 3/24/7/99/22 → 3/20/12/99/21 | 110410 → 110428 | 275 → 272 (1000) |

Exact ratio changes (new − old, from the integers): $-2.1755\cdot10^{-3}$ ($L6k2$), $-5.773\cdot10^{-5}$, $+3.378\cdot10^{-5}$, $-1.296\cdot10^{-5}$, $-3.715\cdot10^{-5}$, $+7.98\cdot10^{-6}$, $+1.739\cdot10^{-5}$ ($L10k4$).

**Why the loads move.** The STEPS rule changes $s_j$ (and so $\mathrm{bw}_j$, $\mathrm{Rr}_j$) and `restep` redraws $A_j$ from its own stream. So the region of every pool is a different set, not a translate. That changes the within-pool region four-sets (the region and wheel–region classes) and, through $\rho_j$ and $\omega_j$, the cross-pool four-sets. The script does not attribute individual load changes to either source. It only asserts that every replay condition still holds.

## Runtime [exact computation]

`python3 -IB density4_random_steps.py > density4_random_steps.log`: 5 min 36 s wall, peak RSS 371 MB (`/usr/bin/time -v`) on a shared host. A second run gave a byte-identical log, sha256 `cde3ba62a9be91a94b3411dc62171cda7bf92fe62c285833d53f57935783de82`. All seeds are fixed strings, so the log is deterministic.
