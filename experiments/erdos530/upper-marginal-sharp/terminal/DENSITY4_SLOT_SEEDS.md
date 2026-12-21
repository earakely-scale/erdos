# Erdős #530 · Common and per-pool wheel slots at layout seeds 2–5

**[exact computation]** Across 40 comparisons at layout seeds 2–5, the common slot lowered the first passing $P$ in **9**, raised it in **1**, and tied in **30**. Decreases accounted for 9 of the 10 changes. The most frequent outcome overall was a tie.

**[proved on paper]** With one pool, $S_1=S_{\max}$, so the two spacings agree at every candidate. The twelve $k=1$ comparisons serve as controls.

| Pools $k$ | Comparisons | Down | Up | Equal |
|---:|---:|---:|---:|---:|
| 1 | 12 | 0 | 0 | 12 |
| 2 | 12 | 2 | 0 | 10 |
| 4 | 12 | 6 | 0 | 6 |
| 8 | 4 | 1 | 1 | 2 |

**[exact computation]** The only increase occurred at $L=6, k=8$ (1 of its four seeds). At that same row, seed 2 raised $P$ eightfold, seed 3 lowered it fourfold, and seed 5 tied. Seed 1 in the earlier SLOT experiment also raised $P$ at $k=8$. The frequency over arbitrary seeds remains open. [Seed-1 results, §3(b)](DENSITY4_SLOT.md)

## What the searches compare

**[exact computation]** Each pair uses the ordinary thresholds $T=L^2$, $V=L^3$ and the same layout seed. In the first search, pool $j$ has wheel spacing $2S_j+1$, where $S_j$ is its label span. In the second, every pool uses $2\max_j S_j+1$. The driver calls `density4_random.search` for both and selects `density4_slot.make_host_common` for the common spacing. The search visits helper counts $h$ in ascending order and, within each $h$, tries $P=T2^i$ for $i=4,\ldots,11$. It accepts the first candidate with exact initial mark loads $T$, all other initial pair loads below $T$, and a successful lexicographic replay. The replay checks the rule-4 mark queries, wheel certificates and end vertex loads below $V$. [Search and thresholds](DENSITY4_RANDOM.md) · [Slot construction and seed-1 comparison](DENSITY4_SLOT.md)

**[exact computation]** The search uses $P$ in the random seed. At fixed $(L,k,h,P,\text{seed})$ both builders draw the same labels and positions. A comparison whose $P$ changes includes a new draw. The table gives the search outcome for each builder, with $M$ the largest host site and $t=k(T-h)$ the number of wheels. The last column divides the common value of $t/(MV)^{1/3}$ by the per-pool value, using the integers before rounding.

## Results by layout seed

**[exact computation]** Both searches chose $h=3$ in all 40 comparisons. For each builder, $P$ is the first passing point on its sampled grid. A single entry gives both values. An arrow runs from per-pool to common. Ratios are rounded for display. [Candidate-by-candidate results](density4_slot_seeds.log)

| $L$ | $k$ | Seed | First $P$ | Largest site $M$ | $t/(MV)^{1/3}$ | × ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 2 | 4,608 | 902,573 | 0.05691 | 1.000000 |
| 6 | 1 | 3 | 2,304 | 729,122 | 0.06111 | 1.000000 |
| 6 | 1 | 4 | 2,304 | 825,038 | 0.05864 | 1.000000 |
| 6 | 1 | 5 | 2,304 | 878,461 | 0.05743 | 1.000000 |
| 6 | 2 | 2 | 4,608 | 21,308,216 | 0.03968 | 1.000000 |
| 6 | 2 | 3 | 9,216 | 33,248,265 | 0.03421 | 1.000000 |
| 6 | 2 | 4 | 4,608 | 23,979,203 | 0.03815 | 1.000000 |
| 6 | 2 | 5 | 9,216 → 4,608 | 37,270,690 → 29,271,996 | 0.03293 → 0.03569 | 1.083856 |
| 6 | 4 | 2 | 18,432 | 930,474,695 | 0.02253 | 1.000000 |
| 6 | 4 | 3 | 18,432 → 9,216 | 1,000,756,577 → 530,525,096 | 0.02199 → 0.02718 | 1.235589 |
| 6 | 4 | 4 | 9,216 | 511,793,045 | 0.02750 | 1.000000 |
| 6 | 4 | 5 | 9,216 | 560,837,555 | 0.02668 | 1.000000 |
| 6 | 8 | 2 | 9,216 → 73,728 | 5,782,332,606 → 36,506,947,176 | 0.02451 → 0.01326 | 0.541056 |
| 6 | 8 | 3 | 73,728 → 18,432 | 34,605,396,733 → 10,874,588,302 | 0.01350 → 0.01986 | 1.470879 |
| 6 | 8 | 4 | 18,432 | 9,680,835,433 → 9,682,203,205 | 0.02065 → 0.02064 | 0.999953 |
| 6 | 8 | 5 | 36,864 | 17,646,073,396 | 0.01690 | 1.000000 |
| 8 | 1 | 2 | 8,192 | 1,312,703 | 0.06964 | 1.000000 |
| 8 | 1 | 3 | 8,192 | 1,393,658 | 0.06826 | 1.000000 |
| 8 | 1 | 4 | 16,384 | 2,450,916 | 0.05655 | 1.000000 |
| 8 | 1 | 5 | 8,192 | 1,325,973 | 0.06941 | 1.000000 |
| 8 | 2 | 2 | 32,768 | 81,925,498 | 0.03511 | 1.000000 |
| 8 | 2 | 3 | 8,192 | 30,872,595 | 0.04861 | 1.000000 |
| 8 | 2 | 4 | 32,768 | 96,050,510 | 0.03330 | 1.000000 |
| 8 | 2 | 5 | 32,768 → 16,384 | 97,517,888 → 60,493,879 | 0.03313 → 0.03885 | 1.172531 |
| 8 | 4 | 2 | 32,768 | 1,610,150,708 → 1,612,041,720 | 0.02602 → 0.02601 | 0.999609 |
| 8 | 4 | 3 | 65,536 → 16,384 | 2,979,363,593 → 888,879,287 | 0.02120 → 0.03172 | 1.496558 |
| 8 | 4 | 4 | 32,768 | 1,553,799,788 | 0.02633 | 1.000000 |
| 8 | 4 | 5 | 32,768 → 16,384 | 1,589,037,881 → 982,002,446 | 0.02614 → 0.03069 | 1.174016 |
| 10 | 1 | 2 | 12,800 | 1,866,179 | 0.07879 | 1.000000 |
| 10 | 1 | 3 | 51,200 | 6,793,310 | 0.05122 | 1.000000 |
| 10 | 1 | 4 | 12,800 | 1,674,099 | 0.08169 | 1.000000 |
| 10 | 1 | 5 | 12,800 | 1,659,971 | 0.08192 | 1.000000 |
| 10 | 2 | 2 | 51,200 | 150,676,521 | 0.03646 | 1.000000 |
| 10 | 2 | 3 | 51,200 | 126,400,335 → 126,927,095 | 0.03866 → 0.03860 | 0.998615 |
| 10 | 2 | 4 | 25,600 | 64,271,631 | 0.04843 | 1.000000 |
| 10 | 2 | 5 | 102,400 | 280,205,008 | 0.02965 | 1.000000 |
| 10 | 4 | 2 | 204,800 → 51,200 | 9,911,493,581 → 2,791,505,228 | 0.01806 → 0.02756 | 1.525575 |
| 10 | 4 | 3 | 204,800 | 8,314,667,981 | 0.01915 | 1.000000 |
| 10 | 4 | 4 | 204,800 → 51,200 | 8,874,635,825 → 2,356,191,128 | 0.01874 → 0.02916 | 1.555894 |
| 10 | 4 | 5 | 204,800 → 102,400 | 8,071,496,456 → 4,657,646,246 | 0.01934 → 0.02323 | 1.201146 |

## Where the common slot raises $P$

**[exact computation]** At $L=6$, $k=8$, seed 2, the per-pool search passed at $P=9{,}216$. At the same grid point the common slot passed the initial-load check, and its maximum end vertex load was $215<216$. The lexicographic replay issued a non-rule-4 query, the queried set differed from the marks, and wheel certification failed. At $18{,}432$ and $36{,}864$ the common slot failed on one initial pair load each. It first passed at $73{,}728$. [Search trace](density4_slot_seeds.log)

Run `python3 -IB density4_slot_seeds.py --row 6 8 --seed 2 --explain-common 3 9216` to reproduce the failed checks.

```text
L=6 k=8 seed=2 builder=common h=3 P=9216 initial_loads_ok=True max_end_load=215 V=216 only_rule4=False query_set_is_marks=False wheel_certificates=False
```

## Runtime and reproduction

**[exact computation]** The first two searches ran sequentially at $(L,k,\text{seed})=(6,4,2)$. The per-pool search took 58.62 s with peak RSS 123,552 KiB. The common search took 117.63 s with peak RSS 198,444 KiB. Both tested six candidates and accepted $P=18{,}432$. Times measure elapsed wall time from just before the search to writing its result. RSS is the peak for the individual Python process on Linux.

**[heuristic]** At the pilot cost of 176.25 seconds per pair, all ten rows at four seeds would take $40\times176.25=7{,}050$ seconds (117.5 minutes) sequentially. This extrapolation uses the pilot rate for every row. Search depth, pool count, and wheel size vary across the grid.

**[exact computation]** The 80 measured searches totalled 148.9 worker-minutes of wall time across overlapping processes. The longest search took 713.72 s and the largest single-process peak RSS was 2,835,164 KiB. [Per-search times and peak RSS](density4_slot_seeds_times.log)

From this directory, run the grid with CPython 3.12 and concatenate its checkpoints in filename order. Each completed builder search is saved by atomic rename. Repeating the command with the same directory skips the completed cases. Use an empty directory for an independent run.

```sh
rows=$(mktemp -d)
python3 -IB density4_slot_seeds.py --checkpoint "$rows" 2> "$rows/timing.txt"
export LC_ALL=C
cat "$rows"/L*.log | cmp - density4_slot_seeds.log
```

For a single case, run `python3 -IB density4_slot_seeds.py --row 6 2 --seed 5 --builder common`. Switch to `--builder pool` for the per-pool search. **[exact computation]** Independent runs of this pair reproduced both case logs byte for byte. A second call with its completed checkpoint directory ran zero searches.

**[exact computation]** The earlier finer-grid per-pool logs overlap this search at 118 candidates across 24 comparisons ($k=2,4$). Every shared candidate had the same pass or rejection, including the reported bad-load count or lexicographic end load on rejections. In the ten cases with the same first passing candidate on both grids, $M$ and $t$ agreed exactly. [Finer-grid logs](density4_seeds.log)

**[proved on paper]** For the universal Sidon-subset coefficient in Erdős #530, Phal with Gemini proved an upper bound of $1-2^{-1{,}050{,}004}$. Bailleul–Riblet proved the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the offline sources is the October 2026 sidon-palomar report, followed by Park's November proof. The slot statistic here measures finite terminal layouts. [Phal–Gemini, Formal Conjectures PR 8984](https://github.com/google-deepmind/formal-conjectures/pull/8984) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/main/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
