# Erdős #530, P6χ2. Test (8) and the least passing grid $P$ over seeds 1–10

This note follows [DENSITY4_JOINT](DENSITY4_JOINT.md) and addresses its **[open]** item, which gives no estimate of the threshold over seeds. Script: `density4_joint_seeds.py`. It imports `density4_joint`, `density4_random` and `density4_wr` and changes none of them. Log: `density4_joint_seeds.log`.

**Setting.** We use the RANDOM construction exactly as `density4_random.make_host(L, k, P, h=3, seed)` builds it, with original $\omega$, $T=L^2$, $w=T-3$ and $n=80$ region sites per pool. The grid is $P=T\cdot 2^i$. `make_host`'s random stream depends on $P$, so the rulers, regions and positions are **redrawn at every grid point**. A "seed" here is therefore a seed of the family of draws, not one fixed layout across $P$. Sections 1–3 use `random`. Section 4 repeats the survey on HOSTM's greedy family (`greedy`): `density4_wr.layout_greedy` (fixed greedy rulers, WR's $\omega$, regions and positions drawn per $(P,\text{seed})$), with pool $j$ placed at offset $1+R a_j$, common $R=2\max_j(\text{width}_j)+1$ and Sidon indices $a_j=2qj+(j^2\bmod q)$, $q=\text{next\_prime}(k)$, as in `density4_steps.host_M`. The Sidon indices make every additive four-set across pools a two-pool match of equal differences, which is what the cross-pool count enumerates.

**Load.** For a pair of host sites, the load is the number of additive four-sets of distinct host sites that contain it. This is the count of `density4_joint.direct_counts`. Within a pool the script counts the pairs at the same difference and the same-pool pairs with the same sum. Across pools it counts by common difference, crediting all four cross pairs. Pool separation is asserted from the coordinates. **Validation [exact computation]:** at $L=6,k=1$, seed 1, the counts reproduce JOINT §1's maxima: at $P=576$ the same-row WW maximum is 37 and two-row WW is 30, and at $P=4608$ WR is 3, same-row WW 33 and two-row WW 22.

## 1. Test (8) on actual draws [exact computation]

For every grid point and every pool $j$, the script computes $B_j(g)=w-1+\sum_i \mathrm{rr}_i(g)$ for every $g\in\mathrm{diff}(D_j)$. It lists each $(j,g)$ with $B_j(g)\ge T$ together with its region-pair sources $(i,\mathrm{rr}_i(g))$. A source is classed **step-multiple** when $g$ is a multiple of pool $i$'s helper step $S_i+1$, which is JOINT §4's obstruction, and **other** otherwise.

| $L$ | $k$ | $T$ | grid $i$ | max $B/T$ over all seeds and grid $P$ | seeds with a failing grid $P$ | failing $P$ (seed: $P$) |
|---:|---:|---:|---|---:|---:|---|
| 6 | 1 | 36 | to first pass +1 | 33/36 | 0/10 | — |
| 6 | 2 | 36 | to first pass +1 | 33/36 | 0/10 | — |
| 6 | 4 | 36 | to first pass +1 | 33/36 | 0/10 | — |
| 6 | 8 | 36 | to first pass +1 | **53/36** | **6/10** | 3: 2304, 9216; 5: 72; 7: 144, 4608; 8: 144, 18432; 9: 4608; 10: 144, 18432 |
| 6 | 16 | 36 | 0–4 (test (8) only) | **53/36** | **5/5** (seeds 1–5) | 1: 144, 288, 576; 2: 72, 144, 576; 3: 36, 72, 144, 288; 4: 36, 72, 288, 576; 5: 36, 288 |
| 8 | 1 | 64 | to first pass +1 | 61/64 | 0/10 | — |
| 8 | 2 | 64 | to first pass +1 | 61/64 | 0/10 | — |

* For $k\le4$ at $L=6$ and $k\le2$ at $L=8$, $\max_{j,g}B_j(g)\le w=T-3$ at every grid point and seed, so (8) never fails there. At $k=8$ the passing grid points reach at most $35/36$.
* **At $k=8$ and $k=16$, (8) fails on real draws.** At $k=8$, 6 of 10 seeds fail at one or two grid points. At $k=16$ every surveyed seed (1–5) fails, at 16 of the 25 grid points $P\le 576$, with 21 failing $(j,g)$ in all. The 9 passing $k=16$ points reach at most 35/36.
* Every failure at $B\in\{52,53\}$ has the same cause, a single foreign pool $i\in\{0,1\}$ supplying exactly 20 region pairs at a multiple $g$ of its helper step $S_i+1$, plus at most one own "other" pair. This is JOINT §4's two-pool obstruction ($32+20=52$), now occurring in the random draws.
* One failure has a different mechanism. At $k=16$, seed 1, $P=144$, $B=36=T$ at pool 14, $g=708$, from four scattered "other" region pairs (pools 0, 1, 1, 14). No helper step is involved.
* (8) is necessary [JOINT §4, proved on paper]. Consistently, at each of the 10 grid points of rows $k\le8$ where (8) fails, the direct count also finds targets at load $\ge T$ [exact computation].

## 2. Least passing grid $P$ [exact computation]

For each (row, seed) the script walks $i=0,1,\dots$ and stops one point after the first grid $P$ at which **no target pair meeting a wheel** has load $\ge T$. These pairs are within-pool WR, same-row WW and two-row WW, plus cross-pool targets. At a grid point where a within-pool target already reaches $T$, the cross-pool count is skipped, since that $P$ fails anyway. It is always run at the passing point. Because the draw changes with $P$, the pass/fail sequence need not be monotone. The column "next fails" counts seeds whose grid point right after the first pass fails again.

| $L$ | $k$ | least $P/T$ median | min | max | next fails | §1 drawn $P/T$ | $P_{\rm all}/T$ (9) | max time / seed | max RSS |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 64 | 32 | 128 | 0/10 | 16, 128 | 6.6817e+06 | 49 s | 30432 KiB |
| 6 | 2 | 128 | 64 | 256 | 0/10 | 128 | 2.0947e+08 | 148 s | 43504 KiB |
| 6 | 4 | 256 | 128 | 512 | 4/10 | 256 | 1.2033e+09 | 324 s | 66620 KiB |
| 6 | 8 | 512 | 256 | 2048 | 2/10 | — | 5.5443e+09 | 1006 s | 117632 KiB |
| 8 | 1 | 128 | 128 | 256 | 1/10 | 32 | 1.3064e+07 | 22 s | 46984 KiB |
| 8 | 2 | 256 | 128 | 1024 | 2/10 | 1024 | 9.0272e+08 | 68 s | 77724 KiB |

Medians of an even sample are the mean of the 5th and 6th values, and these are equal in every row. Times are wall-clock per (row, seed) with three jobs in parallel on a shared machine. The larger $k=8$ times reflect load from other jobs.

* The measured least grid $P/T$ is 64–512 at the median. That is **4–7 orders of magnitude below** $P_{\rm all}/T$ from (9) [exact computation vs. a proved sufficient bound]. The growth with $k$ is about a factor 2 per doubling of $k$ at $L=6$ [heuristic reading of six medians].
* JOINT §1's drawn $P$ lie at or near the measured median: 128 at $(6,2)$ and 256 at $(6,4)$ equal the medians. The values $(6,1)$ at 16 and $(8,1)$ at 32 are below the minimum and fail there, consistent with §1's loads of 37/36 and 67/64.
* At $k=8$, in all six seeds with an (8) failure, the first pass comes **after** a grid point where (8) failed. On seed 8 the point right after the first pass (18432) fails (8) again. On seed 3 the next point fails on loads only. For these draw families, "least $P$" is a property of one draw and not a monotone threshold [exact computation].

## 3. The $k=16$ row: cost and test (8) only

**Measured cost [exact computation].** One full (row, seed) at $k=16$ (`random 6 16 1`) reached only $P\le1152$ in about 30 minutes. At this machine's load, `make_host` alone took 3–5 minutes per $P$, and the within-pool loads add to that. The full least-$P$ search at $k=16$ (grid to $\approx 2^{10}T$) is therefore a cost wall for one turn and is **not** reported. That partial run's output was not used in the log. Instead `--test8 4` runs test (8) alone at $i=0,\dots,4$ ($P=36,\dots,576$), checkpointed per seed. The three parallel workers took 1745–1765 s per seed for seeds 3–5, with 23.9 MB peak RSS. Seeds 1–2 ran in an earlier turn.

| seed | failing grid $P$ (of 36, 72, 144, 288, 576) | failing $(j,g)$: count by cause |
|---:|---|---|
| 1 | 144, 288, 576 | 1×(B=36, four 'other' pairs), 1×(B=53: pool 1, 20 step-multiple + 1 own other), 1×(B=52: pool 0, 20 step-multiple) |
| 2–5 | see §1 table | all B=52 (pool 0, 20 step-multiple) or B=53 (pool 0, 20 step-multiple + 1 own other) |

Over seeds 1–5 there are 21 failing $(j,g)$: 7 with $B=52$, 13 with $B=53$, and 1 with $B=36$. Each of the 20 failures at $B\ge52$ has exactly one foreign pool supplying 20 step-multiple region pairs, pool 0 in 19 cases and pool 1 in one. **[exact computation]** At $k=16$ the RANDOM draws thus violate (8), JOINT's necessary condition, at most small grid $P$. JOINT's sufficiency argument (8)+(9) cannot certify these draws, and a full-acceptance threshold must use a different layout or redraw rulers until (8) passes. Seeds 6–10 at $k=16$ are **[open]** here: at about 29 minutes per seed they did not fit in this turn. The resumable command is below.

## 4. HOSTM's greedy layout (`greedy`) [exact computation unless labelled]

Same grid, same stopping rule and same load count as §§1–2, on the greedy family placed as in `density4_steps.host_M` (see Setting). Rows $L=6$, $k=1,2,4,8$ and $L=8$, $k=1,2$ ran in full for seeds 1–10, three jobs in parallel. The row $k=16$ ran test (8) only, for $i=0,\dots,4$ and seeds 1–10, one job at a time.

**Test (8).**

| $L$ | $k$ | max $B/T$ over all seeds and grid $P$ | seeds with a failing grid $P$ |
|---:|---:|---:|---:|
| 6 | 1 | 33/36 | 0/10 |
| 6 | 2 | 33/36 | 0/10 |
| 6 | 4 | 33/36 | 0/10 |
| 6 | 8 | 35/36 | 0/10 |
| 6 | 16 | **52/36** | **10/10**, at every grid $P$ tested (all 50 points $P=36,\dots,576$ fail) |
| 8 | 1 | 61/64 | 0/10 |
| 8 | 2 | 61/64 | 0/10 |

* For $k\le 8$ the greedy layout never fails (8), unlike RANDOM at $k=8$ (6/10 seeds).
* At $k=16$ every failure is the same: pool 15, $g=273$, $B=52$, with 20 region pairs from pool 0 at a step multiple. **This failure is deterministic, for every $P$ and every seed [proved on paper from the fixed data, checked by exact computation].** The greedy rulers are fixed (`greedy(16)`): $D_0=\{0,1,3,7,12,20\}$, so pool 0's helper step is $s_0=21$, and $D_{15}=\{0,136,273,412,553,693\}\ni 273$. The record set $B=\{0,11,24,34\}$ ($h=3$) does not depend on the draw. Since $273=21\cdot13$ and $13=24-11\in B-B$, Lemma B1 (the $s$-family case, also asserted as `rr == 20` in `density4_steps`) gives $\mathrm{rr}_0(273)=20$. So $B_{15}(273)\ge w-1+20=T+16>T$. Because (8) is necessary (JOINT §4), **no $P$ makes every wheel target of greedy $L=6,k=16$ pass**: its least $P$ is $\infty$, and no cost wall is involved. A scan of all ordered pool pairs $(i,j)$ of the greedy rulers for $g\in\mathrm{diff}(D_j)$ with $s_i\mid g$ and $g/s_i\in B-B$ finds this hit $(0,15,273)$ and no other, for $k\in\{1,2,4,8,16\}$. Hence no such deterministic failure exists for $k\le8$.

**Least passing grid $P$.**

| $L$ | $k$ | least $P/T$ median | min | max | next fails | RANDOM median (§2) | $P_{\rm all}/T$ (9) | max time / seed | max RSS |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 64 | 32 | 128 | 2/10 | 64 | 6.6817e+06 | 15 s | 30616 KiB |
| 6 | 2 | 128 | 64 | 256 | 2/10 | 128 | 2.0947e+08 | 31 s | 43836 KiB |
| 6 | 4 | 256 | 128 | 512 | 3/10 | 256 | 1.2033e+09 | 70 s | 67400 KiB |
| 6 | 8 | 1024 | 256 | 2048 | 1/10 | 512 | 5.5443e+09 | 261 s | 116568 KiB |
| 6 | 16 | $\infty$ (fails (8) at every $P$) | — | — | — | — | — | 76–181 s per seed (test (8), $i\le4$) | 20156 KiB |
| 8 | 1 | 128 | 64 | 512 | 2/10 | 128 | 1.3064e+07 | 20 s | 47392 KiB |
| 8 | 2 | 512 | 128 | 1024 | 1/10 | 256 | 9.0272e+08 | 42 s | 77608 KiB |

Sorted least $P/T$ over seeds 1–10: $(6,1)$ 32,32,32,32,64,64,64,64,64,128; $(6,2)$ 64,64,64,64,128,128,128,256,256,256; $(6,4)$ 128,128,128,256,256,256,256,512,512,512; $(6,8)$ 256,256,512,1024,1024,1024,1024,1024,2048,2048; $(8,1)$ 64,128,128,128,128,128,256,256,256,512; $(8,2)$ 128,256,256,256,512,512,512,512,512,1024. The medians of $(6,8)$ and $(8,2)$ are therefore exact grid values, not averages.

* For $k\le4$ the greedy medians equal the RANDOM medians. At $(6,8)$ and $(8,2)$ the greedy median is one grid step higher. Both families stay 4–7 orders of magnitude below $P_{\rm all}/T$ [exact computation vs. a proved sufficient bound].
* Pass/fail is again not monotone in $P$ ("next fails" column), because regions and positions are redrawn at each grid point.

## Reproduction

```
python3 -IB density4_joint_seeds.py random 6 1 1          # one row/seed, ~50 s
python3 -IB density4_joint_seeds.py random L k s1 s2 ...  # any row
python3 -IB density4_joint_seeds.py --test8 4 random 6 16 s
python3 -IB density4_joint_seeds.py --test8 4 random 6 16 6 7 8 9 10   # [open] remainder, ~29 min/seed
python3 -IB density4_joint_seeds.py greedy 6 2 1         # greedy family (§4), ~20 s
python3 -IB density4_joint_seeds.py --test8 4 greedy 6 16 s   # ~2 min/seed
```

Each (row, seed) prints a deterministic block to stdout, and time and RSS go to stderr. The log concatenates the blocks of all rows in the order $L=6$, $k=1,2,4,8$, then $L=8$, $k=1,2$, seeds 1–10, followed by the $k=16$ test-(8)-only blocks for seeds 1–5, then the same rows for `greedy` in the same order, then the greedy $k=16$ test-(8)-only blocks for seeds 1–10.
