# The Möbius cover inequality by orbit reduction (rows k ≤ 15)

Erdős #530, BOUND P9ab (t-2346465d87). Follow-up to [FRACCOVER5](FRACCOVER5.md) §3 [open]. [Script](fraccover6.py) · [Run log k ≤ 13](fraccover6.log) · [Run log k = 15](fraccover6-k15.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b) for k = 15; k ≥ 17 stays [open].** A faster exact check of FRACCOVER5 §3's lemma: every odd-$K_4$ subdivision $K$ of $H=M(k,k)$ has $\sum_{v\in K}w_{d(v)}\ge D=(2k+2)k^{m-1}$.

## 1. Orbit reduction [paper proof]

Let $s(r,c)=(r,c+1)$ for $c<k-1$, $s(r,k-1)=(k-1-r,0)$ (the strip shift, order $2k$; $s^k(r,c)=(k-1-r,c)$), and $t(r,c)=(r,k-1-c)$. Both map grid edges to grid edges and closure edges $(r,k-1)(k-1-r,0)$ to closure edges, and both keep the layer $d(r,c)=\min(r,k-1-r)$. So the group $\Gamma=\langle s,t\rangle$ (order $4k$, asserted by the script) preserves $H$ and the weights.

FRACCOVER3's check bounds, for a light odd cycle $C$ (face) and centre $h\notin C$, the relaxed cost $w(C)+$ three parity arms avoiding $C$ $-\,2w(h)$. For $g\in\Gamma$, parity distances avoiding $gC$ from $gv$ are the $g$-images of those avoiding $C$ from $v$, with equal costs. So the bounds for $(gC,gh)$ are those for $(C,h)$, and it is enough to check one face per $\Gamma$-orbit.

**Enumeration.** Let $C$ be a light odd cycle with least layer $d$ and $v\in C$ at layer $d$, $v=(r,c)$ with $r\in\{d,k-1-d\}$. Then $s^{-c}v=(r,0)$, and if $r=k-1-d$ also $s^{k}(r,0)=(d,0)$. So every orbit has a member through $(d,0)$ inside layers $\ge d$. `fraccover6.orbit_reps` enumerates exactly those cycles (cost $\le$ FRACCOVER3's cutoff, pruned by least back-cost to $(d,0)$ inside layers $\ge d$), split by path prefix over worker processes, and keeps one canonical member per orbit (least normalised image) with its orbit size.

## 2. Exact rows [exact computation]

The per-face check is `fraccover5._cover_chunk`, unchanged, run on the orbit representatives. Cycle counts are orbit-weighted.

- $k\le11$: the union of the orbits is asserted equal, as a set of normalised cycles, to `fraccover3.light_odd_cycles_pruned`'s output.
- $k\le13$: (cutoff, light odd cycles, cycle/centre pairs) are asserted equal to FRACCOVER3–5's logged rows.
- Every row asserts that the least relaxed face plus three-arm cost is exactly $D$.

| $k$ | $D$ | Cutoff | Light odd cycles | Orbits | Pairs | Time (4 workers) |
|---:|---:|---:|---:|---:|---:|---|
| 3 | 8 | 4 | 1 | 1 | 6 | 0.1 s |
| 5 | 60 | 34 | 11 | 2 | 180 | 0.0 s |
| 7 | 784 | 440 | 99 | 6 | 3,598 | 0.1 s |
| 9 | 14,580 | 8,018 | 415 | 15 | 26,856 | 0.7 s |
| 11 | 351,384 | 190,332 | 1,739 | 45 | 175,274 | 18.4 s (incl. the fraccover3 cross-check) |
| 13 | 10,396,204 | 5,569,394 | 5,253 | 110 | 761,852 | 47 s (FRACCOVER5: 825 s + 556 s enumeration) |
| 15 | 364,500,000 | 193,640,624 | 15,451 | 271 | 3,045,150 | ≈ 28 min enumeration (checkpointed, 1,425 prefix tasks, host load ≈ 8) + 30 s face check |

## 3. Still open

- **[exact computation]** k = 15: the cover inequality holds (least cost = D = 364,500,000). This row is new; FRACCOVER3–5 never reached k = 15, so it has no older log to compare with.
- **[open]** k ≥ 17, and a paper proof for all odd k. Extrapolating the prefix-task times, k = 17 would take several hours here, so the exact row is not attempted.
- **Update (P9bv, t-b09837c1b0):** [FRACCOVER7](FRACCOVER7.md) reduces the paper proof for all odd k to subdivisions meeting the outer row pair of rectangular M(h,k), 5 ≤ h ≤ k (row induction with k fixed, and h = 3 proved), checked exactly for k ≤ 13.

The k = 15 enumeration is checkpointed (`--ckpt DIR`: one JSON per prefix task, keyed by sha256 of k, cutoff, depth and task), so it can run over several turns. The checkpoints are not committed. A reviewer reruns it from scratch (measured ≈ 36 min at 4 workers under load 9–12, see the timing paragraph below; ≈ 28 min at load ≈ 8), or replays it from their own checkpoint directory.

**Update (P9bx, t-5fb4e16cbe):** [FRACCOVER8](FRACCOVER8.md) proves the cover inequality on the five-row hosts M(5,k) on paper for every odd k ≥ 5.

## Reproduce

```sh
python3 -B fraccover6.py > /tmp/fraccover6.log
cmp /tmp/fraccover6.log fraccover6.log          # k ≤ 13, ≈ 1 min, 65 MB
python3 -B fraccover6.py 15 --ckpt /tmp/ck15 > /tmp/k15.log   # ≈ 28–36 min depending on load; rerun the same command to resume
cmp /tmp/k15.log fraccover6-k15.log
```

Timing lines go to stderr, so stdout is deterministic. Peak RSS (GNU time): 65,316 KB for the k ≤ 13 run (57 s wall, 4 workers) and 64,184 KB for the k = 15 checkpoint replay (30 s). The first k = 15 enumeration was spread over several runs (109 tasks, then 1,316 tasks in 779 s at 2 workers). **Measured cold rerun (2026-12-24, fresh checkpoint directory, 4 workers, host load 9–12 from other jobs):** segment 1 ran 1,191 s and was stopped by the turn's time limit at 110/1,425 tasks. Segment 2 resumed from those checkpoints and took 986 s wall (enumeration 937 s, peak RSS 64,348 KB). Total ≈ 2,177 s ≈ 36 min, and stdout is byte-identical to fraccover6-k15.log (cmp). So the cold run fits 30 min only on a lightly loaded host (the earlier ≈ 28 min was at load ≈ 8). Under heavier load, run it in two resumable `--ckpt` segments. The first ~110 prefix tasks (d = 0) take most of the time.
