# Wheel-pair divisibility at 16 pools

## Results at the search cutoff

[exact computation] All 28 completed candidates failed the initial-load test. The two primary scans each ran for 50 minutes in parallel. Seed 1 resumed from the separately measured pilot, and seed 2 started from an empty checkpoint. A third seed used a 25-minute lower-priority run. The remaining two seeds were outside the time budget. The entries below give the last completed candidate at $h=3$ and the next grid point. The full log gives each failure count.

| Seed | Completed candidates | Last $P$ | Pairs failing there | Next $P$ |
|---:|---:|---:|---:|---:|
| 1 | 13 | 36864 | 59 | 52133 |
| 2 | 12 | 26066 | 113 | 36864 |
| 3 | 3 | 1152 | 1156 | 1629 |

[heuristic] K8 found that the reciprocal-slot sum divided by $\ln k$ was nearly constant at $k=2,4,8$, and that the measured fraction times $S_{\rm avg}/k$ roughly doubled at each step. A comparison at $k=16$ requires a layout selected by the same first-pass rule. These prefixes have yet to reach one, so both trends at $k=16$ remain undetermined. The same applies to the maximum $h_6$ relative to 15, the hit fraction and the gcd-corrected estimate on selected layouts.

## Layout selection and cost

[exact computation] The experiment uses the ordinary table at $L=6$, $k=16$, $T=36$. For each seed, the accepted K8 chooser scans the helper counts $h$ in order, starting at 3. At each $h$ it tries $P_j=\lfloor 36\cdot 2^{4+j/2}\rfloor$ for $0\le j\le14$. It selects the first host with the required initial loads and a passing lexicographic replay. The seed for the layout generator includes $P$, so increasing $P$ also changes the rulers and positions. [K8 selection rule](DENSITY4_HDIST_K8.md)

[exact computation] A fresh call to `density4_seeds.classify(6, "ordinary", 16, 3, 576, 1)` rejected the first grid point on seed 1. There were 3,783 pairs with incorrect initial loads. GNU time measured 157.92 s wall, 132.12 s user, 0.62 s system and 321,728 KiB peak RSS for the Python process including imports. An independent run from an empty checkpoint using the driver below found the same 3,783 failures in 397.13 s wall (326,868 KiB peak RSS) while both seed scans were running. Its stdout matched a replay of the saved pilot checkpoint byte for byte.

[heuristic] At the pilot rate, a 9–12 candidate search would take 23.7–31.6 minutes for one seed. Those were the search lengths at $k=8$. Completing all 15 trials at $h=3$ would take 39.5 minutes at that rate, before the cost of any further $h$. The full chooser admits eight values $h=3,4,5,6,8,10,12,16$. If every candidate failed, 120 calls at the pilot rate would take 5 h 16 min per seed. The two primary scans each took about 47 minutes to complete 12 new candidates. At that observed rate, a full 15-candidate scan of $h=3$ would take about 59 minutes per seed. A pass could occur earlier or require another $h$. Shared CPU time, the sampled rulers, and a successful candidate's lexicographic replay affect the elapsed time.

[exact computation] The two primary runs reached their time limits during the next classification and peaked at 281,228 KiB (seed 1, excluding its pilot) and 329,032 KiB (seed 2). Seed 3 peaked at 332,436 KiB and completed its first three calls in 338.6, 592.9 and 305.4 seconds. Only completed calls enter the checkpoints.

## Interpreting a selected layout

[proved on paper] For a pair of wheel sites in pool $j$ at positive distance $d$, $h_6$ counts the other pools $i$ for which $2S_i+1$ divides $d$. Here $S_i$ is the largest mark of ruler $i$. A selected layout has $16\binom{6(36-h)}{2}$ such pairs. The driver calls K8's per-pair checker, which compares divisibility with the quotient-and-remainder definition of $h_6$, and checks the total against the histogram. [Lemma 1](DENSITY4_HDIST_SEEDS.md) · [K8 checker](density4_hdist_k8.py)

[heuristic] Write $f$ for the measured fraction of pairs with $h_6\ge1$, and $B$ for the pool average of $\sum_{i\ne j}1/(2S_i+1)$. The K8 comparisons use $B/\ln k$ and $f S_{\rm avg}/k$. The driver prints these ratios and the estimates rounded to six decimal places. The gcd-corrected estimate accounts for pairs with equal ruler labels at different positions, using the same estimator as K8. Both estimates concern selected layouts.

## Reproduction

Run the commands in this directory. The pilot used Python 3.12.3 and GNU time on Linux.

```sh
cache=$(mktemp -d)
/usr/bin/time -v python3 -IB density4_hdist_k16.py 1 "$cache" --limit 1
```

The driver imports `density4_hdist_k8_choose.row` for the scan order and calls its original classifier for every new candidate. After each call it atomically replaces the seed's JSON checkpoint. Reusing the directory resumes from the first unfinished candidate. A different seed has a separate checkpoint. The optional `--limit N` reproduces the first $N$ candidates, including any already cached. A full run stops at the first pass or at the end of the grid. The scan uses K8's lexicographic acceptance criterion. Its output labels the number of completed candidates if the prefix has no pass. [Driver](density4_hdist_k16.py)

[exact computation] To generate the committed log from fresh classifications, run the following in the same directory. The candidate limits give the lengths of the recorded prefixes. To replay directly from the committed checkpoints, insert `cp density4_hdist_k16_checkpoints/*.json "$cache/"` immediately after `mktemp`. This checks the prefix order and renders the stored classifications. The empty-cache command recomputes them. Omitting a limit continues the corresponding seed search.

```sh
cache=$(mktemp -d)
(
  python3 -IB density4_hdist_k16.py 1 "$cache" --limit 13
  python3 -IB density4_hdist_k16.py 2 "$cache" --limit 12
  python3 -IB density4_hdist_k16.py 3 "$cache" --limit 3
) > "$cache/replay.log"
cmp "$cache/replay.log" density4_hdist_k16.log
```

[exact computation] Replaying the three saved checkpoints reproduced all 28 logged classifications byte for byte. The pilot was also recomputed from scratch. On the accepted $k=8$ seed-1 fixture, the reporting routine reproduced the histogram $(150178,5782,64)$ and the two estimates $0.037319$ and $0.039348$ after checking all 156,024 pairs.

[Experiment log](density4_hdist_k16.log) · [Resumable checkpoints](density4_hdist_k16_checkpoints/)

## Sources

The offline papers place this finite experiment in the context of Erdős #530. Phal and Gemini study the upper bound on the guaranteed size of a Sidon subset. Bailleul–Riblet prove the lower-bound coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ found in the supplied sources is the October 2026 sidon-palomar report. Park gives a separate proof and Lean formalization. [Phal–Gemini, Formal Conjectures PR 8984](https://github.com/google-deepmind/formal-conjectures/pull/8984) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/main/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
