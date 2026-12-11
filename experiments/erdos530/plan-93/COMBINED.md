# Combined-kernel sample for Erdős #530

Lean checks the original slope2 integer cost bound with \(\beta=271/1000\) on all 2,254 edge shifts of the four G1a′ sample centers. The greedy decoder needs 90 intervals. The accepted bisection gives 123 intervals for the same centers. The four-center results are finite checks. The full grid replay and its implication for the real energy inequality are subsequent steps of the 93/100 plan. [Plan](../../../ErdosSwarm/Erdos530Gap93/PLAN.md) · [Integer test, §3](../upper-slope2/NOTES.md#3-the-integer-energy-certificate)

| Length \(n\) | Center \(i\) | Cuts | Shifts | Bisection | Combined, greedy | Least integer slack |
|---:|---:|:---|---:|---:|---:|---:|
| 288 | 0 | none | 289 | 48 | 34 | 3,691,115,049 |
| 768 | 0 | 384 | 655 | 47 | 36 | 2,341,150,522 |
| 1000 | 500 | none | 655 | 14 | 10 | 34,934,787,834 |
| 1536 | 768 | 1152, 384 | 655 | 14 | 10 | 878,582,776 |

Slack is the integer limit minus the cost, minimized over the center's records. Each record contains its inclusive shift-list indices and cuts. Starting at the first uncovered index, the generator tries right endpoints from the end of the list downwards. It takes the first passing endpoint, skipping repeated identical rows after a failure. This finds the longest passing interval even when changing the interval changes the proposed charges. [Records](combined-specs.txt) · [Generator](combined.py)

## Charge updates and final cost

Write \(U=2^{16}\), \(S=2^{32}\), and let \(c_j\) denote an integer charge, extended by zero outside \([0,n]\). Start with \(c_j=U\) at every node. For the five width-weight pairs \((42,54),(108,99),(132,89),(156,332),(192,163)\), store the 383 coefficients

\[
  h_r=\left\lfloor S\sum_{(k,w)}
        \frac{w(k-|r|)_+}{1024\,k^2}\right\rfloor,\qquad -191\le r\le191.
\]

The first ten steps use the original width-146, weight-737 tent. For steps 11 and 12 let \(p_j=\lfloor\sum_z h_{j-z}c_z/S\rfloor\). Each step uses **one** multiplication of two packed natural numbers for this convolution. The product digit at \(j+191\) contains the numerator for node \(j\). A right shift and a mask extract the quotient at every node. Rounding the coefficients loses less than \(383\cdot5U/S<0.03\) in the potential before the quotient is floored.

For each step, with \(b_j=U-8L_j\) from the integer local row, the update is

\[
 c'_j=\max\!\left(0,\ c_j+
     \left\lfloor\tfrac32(b_j-p_j-\lfloor287c_j/1024\rfloor)\right\rfloor\right).
\]

After step 12, reset every node in each inclusive interval \([{\rm cut}-192,{\rm cut}+192]\) to \(U\). For the cost, recompute \(p_j\) by summing the **five individual floors** of \(w\sum_z(k-|j-z|)_+c_z/(1024k^2)\). The verifier tests

\[
 \sum_j\left[287c_j(p_j+5)+1024(b_j-p_j)_+^2\right]
 \ \le\ \left\lfloor( n-240\cdot271/1000)\,287U^2\right\rfloor .
\]

The Python search uses NumPy integer convolutions. The independent scalar replay uses Python integers, two box sums for each original tent, and direct dot products for the two combined steps. It computes \(h_r\) with common denominator \(3{,}063{,}765{,}968{,}879{,}616=1024\,\mathrm{lcm}(42,108,132,156,192)^2\). The Lean fixture checks the packed table literals against their definitions and every decoded cost against this scalar result. [Scalar replay](combined_replay.py) · [Lean decoder](../../../ErdosSwarm/Erdos530Gap93/CombinedDecoder.lean)

## Bounds for 96-bit digits

The update preserves \(0\le c_j\le5U\). Since \(b_j\le U\) and \(p_j\ge0\), the expression before taking the positive part is at most \((1-3\cdot287/2048)c_j+3(U+1)/2\). This is increasing in \(c_j\) and is less than \(5U\) at \(c_j=5U\). The initial charges and the resets satisfy the same bound.

* The combined stencil sums to 3,091,201,873. Each convolution digit is at most \(1{,}012{,}925{,}029{,}744{,}640<2^{50}\). Bits 32 through 50 of a digit suffice for its quotient.
* For an original tent put \(d=1024k^2\) and \(A=w\sum_z(k-|j-z|)_+c_z\). In all six tents \(A d\le (5U)wk^2d<2^{68}\). Multiplication by \(\lceil2^{68}/d\rceil\), followed by a shift of 68, gives exactly \(\lfloor A/d\rfloor\). The upward error before the floor is less than \(1/d\). The largest possible reciprocal product is below \(2^{86}\).
* The integer kernel height is at most 281,139. With \(0\le L_j\le 2\cdot281{,}139\) and the charge bound, both operands of the update's saturated subtraction fit in 25 bits. The guard at bit 95 prevents cross-digit borrowing. The five-tent potential plus five fits in 20 bits, and the shortfall fits in 17 bits.
* At \(n\le1536\) the total cost is at most 40,850,219,122,229,248. Each digit and their sum fit below \(2^{96}-1\), so reducing the packed cost modulo \(2^{96}-1\) sums its digits exactly. The Python integer-array calculations fit in signed 64 bits.

## Shift coverage and clipping

The verifier enumerates \(s=0,\ldots,n\) satisfying \(s\le327\) or \(s>n-327\), and checks every interval against the corresponding slice. Each of the three longer samples has one record crossing the gap between the two shift segments. Lean expands the actual segments and checks equality to the enumerated list for each center.

Each assembled row is checked on all 383 lanes against the maximum over every individual shift. The two regression rows use **physical** shift endpoints. At \((n,i)=(288,100)\), shifts 0–36 and node 65, the largest opponent is 3005 at shift 35. This gives local entry 688. Using only the endpoints gives 785. At \((768,0)\), shifts 647–649 have list indices 533–535. Node 120 gives local entry 835, with the largest opponent at shift 648. The endpoint-only calculation gives 847. [Clipped lookup](sample_lookup.py) · [Full-maximum oracle](sample.py)

## Single-job kernel measurements

For the comparison, both decoders replayed the accepted 79 records with the clipped lookup, one height-table check, 79 cost equalities and 79 limit checks. All 79 costs changed and passed. The four fresh runs used the same machine and Lean options, in the order original, combined, combined, original. The profiler totals cover the whole fixture. The original generator emits its decoder definitions inline, and the combined fixture imports its compiled decoder. [Accepted workload](lookup-specs.txt) · [Earlier machine's timings](kernel-times-lookup.tsv)

| Decoder and workload | Records | Lean profiler, type checking | Wall time |
|:---|---:|:---|:---|
| Original on accepted workload | 79 | 2.04 s, 2.09 s | 16.50 s, 16.88 s |
| Combined on accepted workload | 79 | 1.66 s, 1.67 s | 15.93 s, 15.91 s |
| Combined with full four-center coverage, table and row checks | 90 | 6.47 s | 24.75 s |

On the matched workload, mean kernel type-checking time fell by 19%. The full fixture has 396 theorems including all 90 exact cost equalities, 90 integer bounds, 92 full-row comparisons and four coverage checks. It used 3,364,456 KiB peak RSS. Raising the first expected cost by one makes Lean reject its equality. The coverage verifier also rejects a missing shift, an overlap and an incorrect cut list.

## Reproduction

Run these commands from the repository root in Bash, with Python 3 and NumPy. The generated Lean fixtures and profiling logs go in a temporary directory.

```bash
scripts/check.sh
sample_dir=experiments/erdos530/plan-93
replay_dir=$(mktemp -d)
python3 -B "$sample_dir/combined.py" "$replay_dir/intervals.txt"
cmp "$sample_dir/combined-specs.txt" "$replay_dir/intervals.txt"
python3 -B "$sample_dir/combined_replay.py" "$replay_dir/FourCenters.lean" --specs "$replay_dir/intervals.txt"
lean_args=(-j1 -DwarningAsError=true -Dprofiler=true -Dprofiler.threshold=1)
/usr/bin/time -f 'wall_s %e peak_KiB %M' lake env lean "${lean_args[@]}" "$replay_dir/FourCenters.lean" > "$replay_dir/full.log" 2>&1

mapfile -t specs < "$sample_dir/lookup-specs.txt"
TABLE_CHECKS=0 ROW_EQ=0 python3 -B "$sample_dir/sample_lookup.py" "$replay_dir/Original.lean" "${specs[@]}"
python3 -B "$sample_dir/combined_replay.py" "$replay_dir/Combined.lean" --reference-timing
for run in Original-1 Combined-1 Combined-2 Original-2
do
  /usr/bin/time -f 'wall_s %e peak_KiB %M' lake env lean "${lean_args[@]}" "$replay_dir/${run%-*}.lean" > "$replay_dir/$run.log" 2>&1 || exit 1
done
rg '^[[:space:]]+type checking |^wall_s ' "$replay_dir"/*.log
```

## Shared library tables

The library stores 791 packed lookup words, comprising the height row, 136 center rows and 327 rows for each endpoint. Lean's `eval%` produces the numeral literals from the defining formulas during the build. The kernel checks every center row against the interpolation formula. For each endpoint lane it checks the payment in the center row at the depth determined by that endpoint. Groups of eight rows bound the size of each reduction. The decoder table is checked against `CombinedDecoder.tableSpec`. The theorem `ReplayTables.row_eq` identifies the resulting lookup with `FastLookup.fastRow` for every length, center and list of segments. [Library tables](../../../ErdosSwarm/Erdos530Gap93/ReplayTables.lean) · [Root-only fixture](CheckReplayTables.lean)

The following commands replay the four centers using the library tables. Python supplies an independent exact cost for each interval. Lean checks its equality to the library cost and compares it with the integer limit. The two clipping cases also compare the entire assembled word.

On a single Lean job the 90 cost equalities, 90 limit comparisons and two full-word checks took 1.50 seconds of kernel type checking and 7.50 seconds of wall time, including imports, with 2.88 GiB peak RSS. The minimum slack was 878,582,776. A separate comparison matched all 791 words exactly against `sample_lookup.table_rows()`. Adding one to left word zero caused the first eight-row kernel check to fail.

```bash
replay_dir=$(mktemp -d)
python3 -B experiments/erdos530/plan-93/combined_replay.py "$replay_dir/Shared.lean" --shared-tables
python3 -B experiments/erdos530/plan-93/combined_replay.py "$replay_dir/Words.lean" --shared-tables words
lake env lean -j1 -DwarningAsError=true "$replay_dir/Words.lean"
/usr/bin/time -f 'wall_s %e peak_KiB %M' lake env lean -j1 -DwarningAsError=true \
  -Dprofiler=true -Dprofiler.threshold=1 "$replay_dir/Shared.lean" > "$replay_dir/shared.log" 2>&1
rg '^[[:space:]]+type checking |^wall_s ' "$replay_dir/shared.log"
```

For the underlying Sidon problem, Phal and Gemini give the random-host upper bound. On the lower-bound side, Bailleul and Riblet obtain \(1/(3\sqrt3)\). The October 2026 sidon-palomar report is the earliest full proof of \(2/(3\sqrt3)\) in the offline collection, followed by Park's independent proof. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
