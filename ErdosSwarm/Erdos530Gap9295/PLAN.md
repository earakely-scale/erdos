# Erdős #530: `limsup ℓ(N)/√N < 0.9295` from the four-fifths split — plan

**Target** (`Plan.lean`, compiled through `import ErdosSwarm`):

* `visible_gap_9295 : ∀ N : ℕ, 2 ^ 480 ≤ N → (Erdos530FC.ell N : ℝ) < coeff * Real.sqrt N` with `coeff = 929495/1000000`;
* `limsup_le : limsup (fun N => ℓ(N)/√N) atTop ≤ coeff` (by the accepted `Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap`);
* `limsup_lt : limsup (fun N => ℓ(N)/√N) atTop < 9295/10000`.

`lake env lean ErdosSwarm/Erdos530Gap9295/Plan.lean` prints 1 `declaration uses 'sorry'` warning, for the one open brief below (`edge_rows`), and nothing else. The row constants and brief properties are in the root-imported `Data.lean`, and proved briefs sit in root-imported modules beside it. H2 `host_bounds`, H3 `host_of_events`, the G1c′ coverage step `base_rows_of_edges` and the assembly from the edge rows (`visible_gap_9295_of_edge_rows`, `limsup_le_of_edge_rows`, `limsup_lt_of_edge_rows`) are proved in the root-imported `Main9295.lean`. `Plan.lean` applies them to `edge_rows` for `visible_gap_9295`, `limsup_le` and `limsup_lt`. The library root does not import `Plan.lean`.

The proof is Gap93's (slope2 §§1–6 with the threshold cover, [Gap93 PLAN](../Erdos530Gap93/PLAN.md)) with the four-fifths split of [upper-slope-floor §2.1](../../experiments/erdos530/upper-slope-floor/NOTES.md). That split was checked independently in t-78d07eda92 and t-b6cc0c7a56.

## The row

| Constant | Gap93 (0.93) | Here |
|---|---:|---:|
| gain β | 271/1000 | 2721/10000 |
| certified lengths | 288 ≤ n, 8 ∣ n (and the capped centers) | 300 ≤ n, 2 ∣ n (and the capped centers) |
| R_min, split | 6/5, b = 5/6 | 5/4, b = 4/5 |
| ρ (half the radius mesh) | 1/60 | 1/240 |
| δ = (β − ρ²/R_min)/2 | 29243/216000 | 97951/720000 |
| q = 1 − δ, √q | 0.86462, 0.92985 | 622049/720000, < 0.92949285 |
| ξ (counting lemma) | 1/128 | 1/1024 |
| m₀ = 2^b, N ≥ 2^(2b) | 2^166, 2^332 | 2^240, 2^480 |
| L₁, L | 27·2^43, 9·2^26 | 17·2^64, 2^44 |
| η, γ | 2.98·10⁻⁵, 1.41·10⁻⁴ | 2·10⁻⁷, 2·10⁻⁶ |
| coefficient c | 0.93 | 0.929495 |
| tilt, rate | 1 + 1/1015, 5.55·10⁻⁸ | 1 + 1/64000, 10⁻¹¹ |

**Why even lengths.** The rounding loss ρ²/R_min must keep √q below 0.9295. Every length (ρ = 1/480) gives §2.1's q = 2488181/2880000, √q < 0.92949005. Even lengths (ρ = 1/240) give √q < 0.92949285, which still leaves room for c = 0.929495. Multiples of 4 (ρ = 1/120) give √q ≈ 0.929504 > 0.9295, and multiples of 3 give 0.9294975, which leaves no room for 0.929495. So stride 2 halves the certificate at no cost to the target.

**Why this row.** The counting lemma at the 4/5 split needs ξ = 1/1024. The first-refinement error C0 and the width errors U₀ + U₁ + U₂ must then be below ξ² ≈ 9.5·10⁻⁷, which fails at b = 220 (C0). The coefficient leaves γ ≤ √q(c − √q) ≈ 2·10⁻⁶. [rows.py](../../experiments/erdos530/plan-9295/rows.py) checks slope3's `finite` conditions in exact rationals, with Gap93's f₁ = 18·193/L₁ and the 4/5-split global count (endpoints b = 4/5, 1, concave in between). Output is in [rows.log](../../experiments/erdos530/plan-9295/rows.log).

| Stride | b | c | width/allowance | log count/rate |
|---:|---:|---:|---:|---:|
| 2 (**plan**) | 240 | 0.929495 | < 0.889 | < 0.195 |
| 1 | 240 | 0.929495 | < 0.887 | < 0.195 |
| 2 | 216 | 0.9295 | < 0.889 | < 0.998 |
| 2 | 226 | 0.9295 | < 0.711 | < 0.382 |

c = 0.9295 itself would only give `limsup ≤ 0.9295`, so the plan takes c = 0.929495 and threshold 2^480. T1/T2: the normalized count is below 2.77·10⁻¹² (exact), and the tilt exponent at y = 1 + 1/64000 is 1.420261·10⁻¹¹ (60-digit decimals; optimum y ≈ 1 + 1/64326). `rate = 10⁻¹¹` separates them. The exponent is small, so T2's log enclosures need absolute error well below 4·10⁻¹². Gap78's cubic enclosure error at y − 1 = 1/64000 is of order (y − 1)⁴ ≈ 6·10⁻²⁰.

## The certificate: measured format, size and kernel time

**Format.** Gap93's records `n:i:lo:hi[:cuts]` (greedy-by-bisection shift intervals, the combined decoder, clipped lookup rows), checked by `BoundaryReplay.checkEnds` with the limit `⌊(n − 240·2721/10000)·287·65536²⌋` in place of `CombinedDecoder.limit`. Only the limit changes. Kernel, table, decoder, `Shoulder` cuts and the edge-shift list are Gap93's. No Gap93 replay can be reused, because every record has to be re-checked against the smaller limit.

**Size (Python, [measure.py](../../experiments/erdos530/plan-9295/measure.py), [measure.log](../../experiments/erdos530/plan-9295/measure.log)).** Plan-93's `batch.cover` was run with only `certificate.BETA` raised, on every center (arm pairs a ≤ b ≤ 768) at n = 300–304 and on sampled centers at 17 more lengths up to 1536. Every center passes at both gains. The shortest lengths are where the probe of slope-floor §2 locates the ceiling, and the combined decoder still certifies them at 2721/10000.

| n | records per center, β = 271/1000 | β = 2721/10000 |
|---:|---:|---:|
| 300 (all 151 centers) | 12.00 | 12.82 |
| 304 (all 153) | 11.78 | 12.56 |
| 400 | 10.69 | 11.46 |
| 768 | 10.29 | 10.76 |
| 900 | 9.73 | 9.76 |
| 1000–1536 | 10.00 | 10.00 |

Interpolated over all centers ([estimate.py](../../experiments/erdos530/plan-9295/estimate.py), [estimate.log](../../experiments/erdos530/plan-9295/estimate.log)), this gives:

| Grid | Centers | Records | Kernel-hours |
|---|---:|---:|---:|
| Gap93: 8 ∣ n ≥ 288, β = 271/1000 | 35,173 | ≈ 359,000 | ≈ 2.0 |
| **plan: 2 ∣ n ≥ 300 + capped, β = 2721/10000** | 137,284 | ≈ 1,440,000 | ≈ 8.2 |
| every n ≥ 300 | 273,415 | ≈ 2,870,000 | ≈ 16.3 |

**Kernel time (Lean, [KernelSample300.lean](../../experiments/erdos530/plan-9295/KernelSample300.lean), [kernel300.log](../../experiments/erdos530/plan-9295/kernel300.log)).** `emit_sample.py` turns [specs.py](../../experiments/erdos530/plan-9295/specs.py)'s records for n = 300, centers 0–29 (643 records, `sample-300.txt`), into one `decide +kernel` per center through `checkEnds` at the new limit. All 30 pass. `lake env lean -j1 --profile` reports 9.19 s of type checking: 14.3 ms per record including the first theorem's 3.5 s of table set-up, or 9.4 ms without it. The run used 3.1 GB RSS and 12.1 s wall, at load ≈ 1 on 4 cores. This matches PLAN-93's model t(n) ≈ 10 + 0.013n ms (13.9 ms at n = 300), which the kernel-hour column uses. Accepted Gap93 replays ran 1.6–2.7× slower per record than this model under load (ProgressionRows: 1,011 s CPU for 20,158 records at load 22–45; UpperGrid: about 3,500 module-seconds for 83,850 records).

So G1c″ is about 4× Gap93's replay. That is about 20 shards of ≤ 25 kernel-minutes each (at UpperGrid's 50–220 s per module, about 150–300 modules). Record generation is about 0.14 s per center in Python, about 5.3 CPU-hours for 137,284 centers.

Optional reduction (not measured): the radius rounding only needs (gap/480)²·240/n ≤ 1/72000, that is gap² ≤ n/75. So gaps of 3 lengths are enough from n ≥ 675 and gaps of 4 from n ≥ 1200. W would then take the nearest *certified* radius instead of a uniform mesh, saving about a quarter of the records.

## Reused accepted Lean

* **Verbatim** (constant-free): `Erdos530Gap93.final_rules` (R1–R2), `incidence_packing` (P4), `group_window` (G2), `localRow_interior` (G1c′ coverage), `rowCost`, `localRow`, `K`, `W`, `pay`, `Shoulder`, `localWeight`, `budgetLHS`, `sampleCost`, `recordFrac`, `capA`, `capC`, `survivors`, `leavesT`, `Thresholds.final`. Also the decoder stack `CombinedDecoder`, `FastLookup`, `ReplayTables`, `SegmentRow`, `SegmentReads`, `CostSound`, `ChargeCuts`, `EdgeCover` and the record format of `BoundaryReplay`/`batch.py`. From outside Gap93: `Erdos530Gap.trim_survivors`, `Erdos530Gap.ell_lt_of_host`, `Erdos530Gap78.indepTail_holds`, `Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap`, and `Erdos530Gap94.Cover`/`Matched`.
* **Copied with the new constants** (Gap93 states them for its row): `Main93` (as `Main9295`: H2, H3, coverage and the assembly from `EdgeRows`), `Probability` (T1–T3, H1), `LargeEvent` (T4), `FirstLeafSize` and `Rows` (C1, C0, G2′), `OuterCover` and `SampleCover` (C2, K1 at `LargeHost` = 2^240), `WidthRow` and `Width` (W0′, W), `ScalarRow` (the limit literal `240·271` in the soundness of `cost ≤ limit`), `EdgeCenters` (center list for 2 ∣ n ≥ 300).
* **Generalized in place** (only a length hypothesis changes): `TransferBudget` (its proof ignores `8 ∣ n`; it only uses `288 ≤ n`), `StretchRows`, and `ContinuousLower` (passes `8 ∣ n` through to `AllRows`).
* **Not needed:** `FixedSize`, `DensitySet`, `InfiniteDeletion`, `ProgressionPrefixes`, `UniformProgressions`, `WindowSidon` (applications of the 0.93 bound), and Gap93's per-length replays (`Length288`, `ShortLengths`, `ProgressionRows`, `LengthsMid`, `UpperGrid`, `CappedReplay`), which certify the old limit.

## Briefs (estimates in one-hour turns)

| Brief | Statement in `Plan.lean` | Inputs | Estimate |
|---|---|---|---:|
| G1a″ | `rows_of_checkEnds9295` supplies a row and its prescribed shoulders at each covered edge shift | — | done ([`Soundness.lean`](Soundness.lean)) |
| G1c″ | `edge_rows : EdgeRows`: records for 2 ∣ n ∈ [300, 1536] and the capped centers, Python verify, about 20 kernel shards | G1a″ | 10–15 (parallel) |
| G1c″-0 | framework: [`EdgeCenters.lean`](EdgeCenters.lean) (`LengthRows n`, `even_rows_of_lengthRows`), [`EdgeReplay/Common.lean`](EdgeReplay/Common.lean) (`rangeEndsOK`, one kernel check per center), [`edge_ends.py`](../../experiments/erdos530/plan-9295/edge_ends.py) (`ends`, `lean`, `verify`, `shard`), proof of concept `EdgeReplay/L300.lean` (151 centers, 1,936 records, 39 s, 3.2 GB) | G1a″ | done |
| G1c″ shards | the odd capped lengths (`OddCapped.lean`) and 16 even ranges `EdgeReplay/R<a>_<b>.lean` : `∀ n, a ≤ n → n ≤ b → 2 ∣ n → LengthRows n`; about 20 ms per record, so about 8 kernel-hours in all | G1c″-0 | parallel |
| G3′ | `stretch_rows : BaseRows → AllRows` | — | done (`StretchRows.lean`) |
| G4′–G5′ | `continuous_lower : AllRows → ContinuousLower` | — | done (`ContinuousLower.lean`) |
| E1′ | `transfer_budget : TransferBudget` | — | done (`TransferBudget.lean`) |
| W0′, W | `finite_width`: Lemma 7 with the 4/5 split (counting test with ξ = 1/1024 on b″ ≥ 4/5, nearest even radius R ≥ 5/4 below) and the width row of `rows.py` | E1′, G4′–G5′ | done (`Width.lean`'s `width_of_bounds` with `Rows.lean`'s W0′ `width_row` and G2′ `group_exclusion`; `Plan.lean` derives the brief) |
| C0, C1, G2′ | `first_leaf_size`, with E₁ < ξ² = 1/1024² | — | done (`Rows.lean`: C0, G2′; `FirstLeafSize.lean`: C1) |
| K1, C2 | `outer_cover` (`sample_cover` at 2^240) | C1 | done (`OuterCover.lean`) |
| T1 | `count_rate` | — | done (`Probability.lean`) |
| T2–T3 | `leaf_tail` (tilt 1 + 1/64000, rate 10⁻¹¹) | — | done (`Probability.lean`) |
| T4 | `large_event` (`large_event_of_count_rate` with the T1 inequality as a hypothesis) | T1 | done (`LargeEvent.lean`; `Main9295.lean` applies it with `count_rate`) |
| H1 | `exact_size_mass` | — | done (`Probability.lean`) |
| H2, H3, G1c′ coverage, assembly, limsup | proved in `Main9295.lean` (from `EdgeRows`) | — | done |

About 25 turns, 10–15 of them in the parallel replay. The critical path is G1a″ → G1c″. Every other brief is a copy or a small generalization and can start at once.
