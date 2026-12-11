# Erdős #530 at \(93/100\) from \(2^{332}\) — plan

**Status (t-ecda200b46): the plan is complete.** The root-imported `Final93.lean` proves G1a′–G1c′ `Final93.edge_rows : EdgeRows` with no hypotheses, from the per-length replays (`Length288`, `ShortLengths`, `ProgressionRows`, `LengthsMid`, `UpperGrid`, `CappedReplay`), and the unconditional `Final93.visible_gap_93 : ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N`. `Plan.lean` closes `edge_rows` by citing it, so `lake env lean ErdosSwarm/Erdos530Gap93/Plan.lean` prints no `declaration uses 'sorry'`.

**Earlier status (t-7055d9ed1f):** `Plan.lean` compiles through `import ErdosSwarm`. The original assembly of `visible_gap_93` had 20 open declarations. The briefs table records progress. Each lemma takes its inputs as hypotheses. H2 `host_bounds`, H3 `host_of_events`, the G1c′ coverage step `base_rows_of_edges` (with `localRow_interior`), `outer_cover` and `finite_width_of_edge_rows` are proved in the root-imported `Main93.lean`, which also exports `visible_gap_93_of_edge_rows : EdgeRows → ∀ N, 2 ^ 332 ≤ N → ℓ(N) < (93/100)√N`. So G1a′–G1c′ `edge_rows` is the only open obligation, and `Plan.lean` closes `visible_gap_93` in one line from it. The library root does not import `Plan.lean`. Check it with `lake env lean ErdosSwarm/Erdos530Gap93/Plan.lean`; it prints only `declaration uses 'sorry'` warnings.

Target: `visible_gap_93 : ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N`. The proof is slope2's row \(b=166\): \(\delta=29243/216000\), \(q=186757/216000\), \(\eta=0.0000298\), \(\gamma=0.000141\), \(L_1=27\cdot2^{43}\), \(L=9\cdot2^{26}\), \(\beta=271/1000\), \(\rho=1/60\). It was checked independently in t-047f869d99. [slope2 §§1–6](../../experiments/erdos530/upper-slope2/NOTES.md) · [Independent check](../../experiments/erdos530/upper-slope2/VERIFY.md) · [Threshold cover and refinements](../../experiments/erdos530/upper-slope-threshold/NOTES.md)

## Which route

The 0.94 Lean proof follows the original slope paper. It uses a seed-graph cover with \(w=m^{1/16}\) and the ordinary five rules. Neither fits at \(2^{332}\).

* At \(m=2^{166}\) the seed-graph cover costs about \(2w^{14}(1+\tfrac98\log m)/m\approx10^{-4}\) per unit of \(m\). The tail rate of the row is \(5.67\times10^{-8}\).
* With the ordinary rules at the row's level, the record fraction is about \(18A/L\), roughly 22 times the Lemma 5 value \(1.53/L\). The count then exceeds the rate about 18-fold. Raising \(L\) enough breaks the width condition through the \(L^2/\sqrt m\) term of \(U_0\).

So the plan follows the threshold route. Its parts are slope2 Lemma 6 (the \(p\)-sample cover), the first refinement at \(L_1\) with the Lemma 2 exclusion, the final refinement with the Lemma 5 thresholds \((L,2L,8L^2,16L^2,1024L^3)\), and the incidence-by-incidence packing of threshold Lemma 4. Kernel, transfer and certificate come from slope2 §§2–3.

slope2's row uses the first-record fraction \(f_1=12\cdot193/L_1\). Gap103's `fixed_card_le_of_level` and `leaf_count_of_level` need \(18\le\rho L_1\), so the plan uses \(\rho=18/L_1\): \(f_1=18\cdot193/L_1\), with \(\log(L_1/18)\) in `OuterCover` and `count_rate` (cx-brisk-tern, review 27205). Then \(\kappa-f_1\ge43/50\) still holds, and in floating point the row's normalized count is \(5.4782\times10^{-8}\) (it was \(5.4634\times10^{-8}\) with 12). The tilt exponent at \(y=1+1/1015\) is \(5.6730\times10^{-8}\). `Plan.lean` separates them with the rate \(111/(2\cdot10^9)\). The width test of this row has only 0.1% slack (`check.py` prints width/allowance < 999/1000).

## The certificate: measured format and kernel time

slope2's Lemma 4 is checked by `certificate.py`. Its decoder is deterministic: from unit charges it runs 10 trial iterations with one window of length 146, then 2 iterations with the five windows. It then tests the integer cost inequality. A record is therefore only \((n,i,\text{shift interval},\text{cuts})\): the kernel can recompute the charges, and no charge payload is stored.

| Measured quantity | Result |
|---|---:|
| Arm pairs / extensible centers / center-shift cases | 34,501 / 769 / 21,287,095 |
| Certified shift intervals (= records) | 516,096 |
| Python replay, one contended core | 6 min 13 s |
| Intervals per center, depth ≥ 128 | exactly 14 for \(n\in\{768,1000,1200\}\) and for depth ≥ 192 at every sampled \(n\); 12–14 at \(n=512\); 16–18 at \(n=288\) (17 at \(i=128\)) |
| Intervals per center, depth < 64 | about 21 (max 56 at \(n=288\)) |
| Greedy maximal intervals instead of bisection | 10 per interior center; 34 instead of 48 at \((288,0)\) |

`experiments/erdos530/plan-93/sample.py` emits a Lean file that replays this decoder in packed base-\(2^{96}\) arithmetic. Each window is one product with a tent polynomial. Lane-wise floors use a reciprocal multiplier and a shift by 68. The cost inequality uses bit-plane products. Every emitted record has a theorem `cost<k>_eq` stating that the Lean cost **equals** the Python cost of `dual_upper`, plus a theorem that it is at most the limit. Both are proved by `decide +kernel`. A deliberately wrong cost fails. Times are Lean's `type checking` profile with `-j1`, run sequentially. Each record is evaluated twice (two theorems). [Timing table](../../experiments/erdos530/plan-93/kernel-times.tsv)

| Sample | Records | ms per evaluation | Peak RSS |
|---|---:|---:|---:|
| \(n=288,\ i=0\) | 3 | 14.8 | 1.9 GB |
| \(n=768,\ i=0\), cut 384 | 47 | 16.3 | 2.2 GB |
| \(n=1000,\ i=500\) | 14 | 24.4 | 2.2 GB |
| \(n=1536,\ i=768\), cuts 1152 and 384 | 14 | 29.8 | 2.3 GB |

With \(t(n)\approx10+0.013n\) ms over the actual \((n,i)\) distribution, a **direct replay of all 516,096 records needs about 10,500 kernel-seconds (2.9 h)**. Gap94's whole G1c replay took 940–1,275 s. In sample B, the 10 trial iterations take 7.8 ms per record and the 2 five-window iterations another 7.7 ms. The final test takes 3.8 ms.

Three reductions are measured or directly estimable:

1. A Lean-side decoder with one combined kernel per full iteration, in place of five floored windows. The full iterations should drop from 7.7 ms to about 1.5 ms. The Python twin must then redo the bisection.
2. Greedy maximal intervals instead of bisection: about 25% fewer records.
3. Local rows from shared tables. The transfer amount `PAY[r][d]` is nonincreasing in the depth \(d\) (all seven `AMOUNTS` rows are). For each lane \(j\), first intersect its shifted image interval \([s_0+j-i,\,s_1+j-i]\) with \([0,n]\). The image depth is concave on it, so the smallest depth, and with it the largest `PAY` and the worst entry, is at an endpoint of that intersection. Only if the intersection is empty does the lane take the absent-map entry \(2dK_r\), which dominates every in-range entry. Taking the maximum at the unclipped endpoints is wrong. On the bisection record \(n=288,\ i=100,\ s\in[0,36]\) with \(j=65\), the endpoint entries are −3527 and 2908, but at \(s=35\) the image node is 0 and the entry is 3005 (cx-brisk-tern, note 27059). `certificate.py`'s replay takes the full maximum and is correct. The same error appears on \(n=768,\ i=0,\ s\in[647,649]\), \(j=120\): the unclipped shortcut gives 847 where the oracle gives 835 (cx-north-wren, note 27073).

**Measured (reduction 3).** `experiments/erdos530/plan-93/sample_lookup.py` builds each local row **in Lean** from shared table rows. `lrow a` holds lane \(l\mapsto\)`PAY[|l−191|][min(135, max(0, a+l−191))]` and `rrow t` the mirror image. `crow d` holds the center's own `PAY[·][d]` and `krow` holds \(K_r\). A record is only \((n,i,\text{segments},\text{cuts})\). A shift interval that straddles the gap of the shift list (\(n>654\)) has two segments. `segMask` keeps exactly the lanes whose image meets \([0,n]\), and `assemble` takes the masked lane-wise maximum, `min(2K, K+C−worst)`, with \(2K\) on uncovered lanes. The sample has 79 records: samples A–D plus \((288,100,[0,36])\), with 4 at \(n=288\), 47 at 768, 14 at 1000 and 14 at 1536. The specs are in `lookup-specs.txt`. All theorems are proved by `decide +kernel`:

* `row<k>_eq`: for all 79 records, the Lean-assembled row **equals** the Python oracle row `sample.local_row`, which takes the full maximum over every shift. This includes both records above.
* `cost<k>_eq` and `check<k>`: the decoder run on the assembled row gives exactly the Python cost, which is within the limit.

The four files were run one after another with `-j1` on a loaded machine (load average 14.8 on 4 cores). [Timing table](../../experiments/erdos530/plan-93/kernel-times-lookup.tsv)

| File (79 records) | Theorems | `type checking` |
|---|---:|---:|
| rows as Python literals (`sample.py`) | 158 cost/check | 8.90 s |
| rows assembled in Lean (`ROW_EQ=0`) | 158 cost/check + `krow_ok` | 8.99 s |
| table checks only | 41 (`krow`, 40 table rows) | 6.27 s |
| table checks + `row<k>_eq` | 41 + 79 | 7.62 s |

So the lookup adds nothing measurable per evaluation: 0.09 s over 158 evaluations, which is within noise. Each `row<k>_eq` takes about 17 ms, including the comparison. On this machine an evaluation takes 56 ms, against 20 ms for the same records in the table above, so only the ratios carry over. The one new cost is fixed. The tables have 791 rows (327 `lrow`, 327 `rrow`, 136 `crow`, `krow`; `a, t ≥ 326` are clipped to 326). Each row is a 9,192-hex-digit literal, **7.3 MB** in one shared module. Each is checked once against `payTable` in at most 153 ms here, so **about 2 kernel-minutes in total**.

Together these give about 390,000 records at about 11 ms, **≈ 1.2 kernel-hours**. That is about 4.5 times Gap94's G1c, or 5–6 shard submissions of under 30 kernel-minutes each (under 10 minutes of wall time on 4 jobs). Per-record data is about 40 bits, under 2.5 MB of literals. The 7.3 MB of table rows comes on top, imported by every shard.

**slope3 is not worth carrying for 0.93.** Its \(b=166\) row is identical: same \(L_1, L, \eta, \gamma\). Its certificate runs every length (`STRIDE = 1`): 4,035,699 intervals and 166,438,947 cases, 7.8 times slope2. It only improves rows below 0.93.

The G1a′ four-center sample now implements reductions 1–3 together. Lean replays 90 greedy intervals covering 2,254 edge shifts and checks every integer cost against a scalar oracle. The original bisection uses 123 intervals for these centers. On the matched 79-record workload, the combined decoder reduced mean kernel type-checking time by 19%. [Decoder, checked records and timings](../../experiments/erdos530/plan-93/COMBINED.md)

## Reused accepted Lean

Reused verbatim from outside Gap94:

* `Erdos530Gap/Assembly`: `trim_survivors` (H3) and `ell_lt_of_host` (Main).
* `Erdos530Gap/Queries`: `State`, `Query`, `advance`, `chooseQuery`, `active`, `steps` and `follow`. `queryT`/`runT` reuse the first six. `follow` is the `Thresholds.ordinary` case (R0). The generalized rules are in the root-imported `Erdos530Gap93/Data.lean`; R0 is proved in the root-imported `Erdos530Gap93/Rules.lean`.
* `Erdos530Gap103`: `leaves`, `edgeFreeQuadruples`, `iso`, `isoR`, `fixed_card_le_of_level` and `leaf_count_of_level`. The last two give the first refinement at \(L_1\) (C1, C2) with density \(\rho=18/L_1\), the smallest their hypothesis \(18\le\rho L_1\) allows.
* `Erdos530Gap96`: `diffCount`, `sumCount`, `progCount`, `packed_heavy_list_of_common_hits` and `Discard96.discard_core` (P4). Both need generalizing in P4. `packed_heavy_list_of_common_hits` assumes \(2nJ\le H^2\), but at \(K=16\) P4 only supplies \(16nJ/15\le H^2\). `Discard96.discard_core` assumes a unique listed map at every outsider and gives a \(4nLH\) light-map term. The incidence-level choice of map and the \(2nLH\) bound need the argument of threshold Lemma 4 (cx-north-wren, note 27225).
* `Erdos530Gap78`: `IndepTail` and `indepTail_holds` (T3), `log_cubic_bounds` (T2) and `forceN` (G1a′).

Every Gap94 module, and what carries over:

| Gap94 module | Carried over to 0.93 |
|---|---|
| `Data` | `Cover` (used verbatim by `Plan.lean`), `RepBound`, `Matched`, `point`. Not reused: the seed graph, `loss`, the kernel `W`/`V` and the grid definitions. |
| `FirstCover` | `small_subsets_card` counts the samples in K1. `first_cover` itself (the seed-graph cover) is replaced by K1. |
| `OuterLeafSize` | `repBound_two_of_sidon` (seed \(J=2\) in C1) and `card_matched_le` (G2). `outer_leaf_size` is the pattern for C1. |
| `OuterCover` | `outer_cover_of_parts` is the pattern for C2. `first_leaf_count` is stated for \(w^{18}\) containers; C2 uses Gap103's `leaf_count_of_level` directly. |
| `ScaledLower` | `point_iso` and `point_mem_Icc` verbatim. `point_iso` is exactly `mapShift`. `scaled_lower` is the pattern for the averaging step in W. |
| `LocalReps` | `terminal_matching_card_le`, generalized: it assumes termination under the ordinary thresholds, and R1 needs it under the final thresholds \((L,2L,8L^2,16L^2,1024L^3)\). Also `local_reps` as the pattern for R1 `reps` (\(J=32L^2+8L\) instead of \(3L^2\)). |
| `Census` | `terminal_census` is the pattern for R2 (`quadruples`, `progressions` with the final thresholds). |
| `PackedUpper` | Pattern only. `MappedPacking`'s loss has \(8n^2J|S|/H^2\) and \(8nLH\). At the best \(H\) it gives \(D/M\approx32L^{4/3}m^{-1/3}\approx4\cdot10^{-4}\). The budget is \(\approx9\cdot10^{-7}\), so P4 (threshold Lemma 4) is new. |
| `Transfer` | `transfer_budget` is the pattern for E1′. The right-rectangle sum and the seed diagonal/excess terms carry over. |
| `GridCheck`, `GridSound` | Template for G1a′. The lane lemmas of `GridSound` (`testBit_lane` … `lane_mul`, `lane_lt`, `pack96_eq`, `sum_bits`, `products_ev`, `le_of_allGE`) are kernel-independent and reused verbatim in G1b′. |
| `GridCover`, `GridBase`, `GridReplay` | `Good`/`scan`/`Inv`/`direct_of_inv` are the coverage pattern for G1c′, and the sharding is copied. |
| `StretchRows`, `UnitWindow`, `UnitWindowInt` | Pattern for G3′ (insertion at a cut, `pot_eq_one_of_unit_window`). The new kernel needs its own `kn` facts. |
| `GridRows`, `ContinuousLower`, `RadiusLoss` | Pattern for G4′–G5′. `radius_rounding_loss_le` is reused with \(R_{\min}=6/5\) and multiples of \(1/30\) in W. |
| `AlphaUpper`, `Width` | `interval_powers` and the patterns of `alpha_upper`, `nearest_radius`, `error_row` and `width_of_bounds` (W). |
| `LargeEvent` | Pattern for T4 (`final_leaf_count`, `final_fixed_card`). |
| `Probability` | `tilt_rate`/`leaf_tail` are the patterns for T2/T3. `exact_size_mass`'s proof only uses \(0<q<1\); H1 copies it with `host93`. |
| `Main94` | `host_bounds` and `host_of_events` are proved again in `Main93.lean` for \(2^{332}\) and 93/100. |
| `SeedFacts`, `GraphRecords`, `SeedDegree` | Not used: they belong to the seed-graph cover. |

## Numerical rows already checked

The plan's numerical statements are C0 `first_error`, G2′ `group_exclusion` and W0′ `width_row`. Each was evaluated in exact rationals and 60-digit decimals. All hold. C0 and G2′ are proved in the root-imported `Rows.lean`, against the definitions in the root-imported `RowParameters.lean` and `Data.lean`; their fixture is `experiments/erdos530/plan-93/CheckRows.lean`. T2 `tilt_rate` (with T3 `leaf_tail` and H1 `exact_size_mass`) is proved in the root-imported `Probability.lean`. Its exponent \(5.6730\times10^{-8}\) exceeds the rate \(5.55\times10^{-8}\) by \(1.23\times10^{-9}\), and Gap78's cubic log enclosures lose under \(10^{-12}\). The fixture is `experiments/erdos530/plan-93/CheckProbability.lean`.

| Row | Value | Bound |
|---|---:|---:|
| \(E_1\) | \(5.729\times10^{-5}\) | \(\xi^2=6.104\times10^{-5}\) |
| \(U_0+U_1+U_2\) | \(9.34\times10^{-7}\) | \(\xi^2\) |
| \(W_0(U_0/\sqrt{6/5}+U_1+U_2R_*)\), \(W_0=68.638\) | \(5.8493\times10^{-5}\) | \(2(1-\rho)\eta=5.8607\times10^{-5}\) (ratio 0.998) |

Lean verifies all seven W0′ inequalities, including the grid row. [WidthRow.lean](WidthRow.lean)

`payNum` in `Plan.lean` equals `certificate.py`'s `PAY` on all \(193\times136\) entries. Reproduce with `python3 experiments/erdos530/plan-93/pay_check.py > PayCheck.lean` and `lake env lean PayCheck.lean`, which prints `[]`.

## Briefs (estimates in one-hour turns)

| Brief | Statement in `Plan.lean` | Inputs | Estimate |
|---|---|---|---:|
| K1 | `sample_cover` (slope2 Lemma 6), in `SampleCover.lean`. A point outside the Sidon target \(I\) is represented by the triples \(a+b=x+c\) in \(I\), \(b\ne c\); a disjoint subfamily has at least a twelfth of them. The signed-difference count and Cauchy–Schwarz over 16 cells leave fewer than \(192m\) exceptional points with fewer than \(m/1024\) triples, and a \(p\)-sample with \(p^3=24576\log M/m\) excludes every other outside point. | — | proved |
| R0 | `followT_ordinary`, in `Rules.lean` (t-e44bba0cc3) | — | proved |
| R1–R2 | `final_rules : FinalRules` (threshold Lemma 5). The prefix insertion counts give the record bound (4). The Sidon path, replay and terminal bounds on degree, representations, quadruples and progressions give the other six fields. [FinalRules.lean](FinalRules.lean) | R0 | proved |
| P4 | `incidence_packing` (threshold Lemma 4). Two generalizations of Gap96: `packed_heavy_list_of_common_hits` assumes \(2nJ\le H^2\), and at \(K=16\) P4 only supplies \(16nJ/15\le H^2\). `Discard96.discard_core` assumes a unique listed map at every outsider and gives a \(4nLH\) light-map term. The incidence-level choice of map and the \(2nLH\) bound follow threshold Lemma 4. First step P4a, the inverse-closed heavy list under P4's hypotheses (\(|\Lambda|\le 2Kn/H\), \(\sum_\Lambda w\le 2Kn\)), is `heavy_list_of_repBound` in `HeavyList.lean`. Step P4b, the crossed-edge discard with an arbitrary map per outsider and light-map term \(2nLH\), is `ChoiceDiscard.discard_choice` in `ChoiceDiscard.lean`; it leaves the unchosen incidences to be bounded by the choice of map. Step P4c, `incidence_packing` in `IncidencePacking.lean`, picks at each outsider a listed map of largest weight \(w_g=|\{a\in S: g(a)\in B\}|\); Gap96's `card_hits_inter_le` then bounds the unchosen incidences by \(\tfrac12J|\Lambda|\sum_\Lambda w\le2K^2n^2J/H\). | — | proved |
| G2 | `group_window` (slope2 Lemma 2), in `GroupWindow.lean`. Its groups are `group S B g t`: outsiders with `g u = t` and `iso t u ∈ S`. Outsiders without a map are left out, as in slope2 §1. The window bound uses \(D=\lceil\theta M\rceil\) and the weights \(1/\sqrt2\) on \(A_t\cup B_t\). | — | proved |
| G2′, C0 | `group_exclusion`, `first_error` | — | proved |
| C1 | `first_leaf_size`, in `FirstLeafSize.lean`. Gap103's record lemmas are applied at density \(\rho=18/L_1\) (their hypothesis \(18\le\rho L_1\)), so \(f_1=18\cdot193/L_1\). The census on \(U=S\cup B\) gives \(4Q_4\le|U|(L_1^3+8L_1^2)\), and \(e_0\le\xi^2\) is checked directly. | P4, G2, G2′, C0 | proved |
| C2 | `outer_cover_of_parts`, in `OuterCover.lean` | K1, C1 | proved |
| E1′ | `transfer_budget` (Lemma 3, paired phases). Stated only at the grid radii \(R=n/240\), \(288\le n\), \(8\mid n\), as `ContinuousLower` is. Off the grid it is false: \(M=4,\ R=1/480\) gives 121.47 against \(2W=103.64\) (note 27059). \(\lfloor240R\rfloor\ge288\) is not enough either: \(M=2311,\ R=2311/1920\) gives cross weight 1933.04 against \(M/R=1920\), because a host point rounds to node 289 (note 27073). W only uses certified radii. Proved in `TransferBudget.lean`. | — | proved |
| G1a′ | packed decoder with combined kernel, greedy intervals; Python twin. Local rows from the 791 shared table rows by `sample_lookup.py`'s clipped `segMask`/`assemble` (measured above) | — | 2 |
| G1b′ | soundness to the integer form of (6) | G1a′ | 3 |
| G1c′ | `edge_rows` by 5–6 replay shards. These cover the shifts `certificate.py` checks, `s ≤ 327` or `s > n − 327`. `base_rows_of_edges` (proved) extends them to all `s`: `K` and `pay` vanish from radius 192 and the depth is clipped at 135. Centers and lengths are done in `EdgeCenters.lean`: `centers n` is `certificate.py`'s list (35,173 centers), and `edgeRows_of_lengthRows` assembles `EdgeRows` from per-length `LengthRows n`. With `EdgeCover`'s packed covers, `edgeRows_of_lengthCoversOK` needs one Boolean check `lengthCoversOK tb records n` per length. | G1b′ | 3 |
| G3′ | `stretch_rows`, in `StretchRows.lean` | G1c′ statement | proved |
| G4′–G5′ | `continuous_lower`, in `ContinuousLower.lean`. The broad tents are window Gram matrices, so \(T=K-\tfrac{287}{1024}I\) is PSD and (6) follows from \((z-c)^\top T(z-c)\ge0\). At each phase the incidence weight is the local row of the rounded outsider (reflected for a reflection), and averaging the phase with Gap75 `integral_floor_sub` gives (5). | G3′ statement | proved |
| W0′ | `width_row` | — | proved |
| W | `width_of_bounds` (Lemma 7), in `Width.lean`. A maximum independent set has \(x\le1+\eta/2\) (window bound with no outsiders). For \(b''\ge5/6\) the error at \(R=1\) is below \(\xi^2\), and G2 with (2) excludes the leaf. For \(b''<5/6\) the budget at the radius nearest \(1/b''\) contradicts the averaged lower bound, since \(\beta-2\delta=1/4320\) and \(R\ge6/5\) absorb the rounding loss. | R1–R2, P4, G2, G2′, E1′, G4′–G5′, W0′ | proved |
| T1 | `count_rate` | — | proved |
| T2 | `tilt_rate` | — | proved |
| T3 | `leaf_tail` | T2 | proved |
| T4 | [`large_event`](LargeEvent.lean) counts the leaves whose records and independence numbers reach the target. The record bounds at \(0\) and \(17/20\) give the exponent `finalCost M`. | C2, R1–R2, W, T3, T1 | proved |
| H1 | `exact_size_mass` | — | proved |
| Main | `visible_gap_93_of_edge_rows` in `Main93.lean` (with H2, H3, `outer_cover`, `finite_width_of_edge_rows` and the G1c′ coverage `base_rows_of_edges`) | all but G1a′–G1c′ | proved |

The total is about 42 turns. The briefs with no inputs can start at once: K1, P4, G2, E1′, G1a′ and T1. The critical path is G1a′ → G1b′ → G1c′, about 8 turns. G3′ and G4′–G5′ only need the statements, so they can run beside it.
