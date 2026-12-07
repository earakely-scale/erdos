# Erdős #530 in Lean: the plan for 24/25 (`visible_gap_96`)

**The library root exports the plan lemmas marked as proved below.** A1 is in [InitialRow.lean](InitialRow.lean).
A2 and A3 are in [Fingerprint.lean](Fingerprint.lean). A4 is in [Cover.lean](Cover.lean).
B1, B2 and B4 are in [Refined.lean](Refined.lean).
T2, T3 and T5 are in [Host.lean](Host.lean). T1 is in [PairTail.lean](PairTail.lean).
W2 is in [Progressions.lean](Progressions.lean). W4 is in [Energy.lean](Energy.lean).
The brief W5b (the charge inequality, a step of W5 with
no lemma of its own in `Plan.lean`) is in [Charge.lean](Charge.lean).

Every plan lemma is proved (W3 last, in [Discard.lean](Discard.lean)). The library root
imports [Main96.lean](Main96.lean), which exports `graph_width_96` (W7),
`large_sidon_probability_96` (T4, with the plan's statement; `large_sidon_probability_96_holds`
supplies A4, T1 and the accepted `Erdos530Gap78.indepTail_holds`) and the target
`visible_gap_96`, with no `sorry` in their dependency cone. [Plan.lean](Plan.lean) is now a pointer to it.

```lean
theorem visible_gap_96 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N
```

`Erdos530FC.ell` is the Formal Conjectures `ℓ` used by `visible_gap_75`. The paper proof is
`experiments/erdos530/upper-deletion-sharper/NOTES.md` (t-6c129cad52, accepted): Theorem 1
and its "Finite calculation for 24/25" (§5). Its outer cover is the fixed `2/25` row
(`R = 25/2`, `s = 2400`) of `experiments/erdos530/upper-large-deficit/NOTES.md` §§4–5.

## What the plan uses from the paper, and what it does not

The finite proof of 24/25 needs only the following:

* the outer cover at `σ = 2/25`;
* the refinement and its counts (§2, first paragraph; §5);
* the finite form of the terminal width `t < (25/2)λ` (§§2–4, §5 up to (12));
* the old graph mean `q(x + (1 − q)t)`;
* concentration.

**Not needed for 24/25:** Lemma 2 (the crown exchange), Lemma 3, the corollary (6), the
"previous crossover" corollary and Proposition 5. They prove the remarks about `√(31/32)` and
`0.98662`, not 24/25. §5's mean bound `f + q·max{1 + (sδ − 1)σ, 1 + 10⁻⁶ + sδλ₀}` is the old
graph mean evaluated at `t < sλ`. In Lean that mean is already inside the tilted tail
`IndepTail`, whose bound is `y^(-t)(A²/B)^α (B/A)^n`. These parts of the paper are listed under
"Not planned" below.

Changes from the paper's finite calculation. Each one was checked numerically this turn;
the scripts are in `experiments/erdos530/plan-96/`.

* **Fixed level `L = 2^46`** instead of `⌊2^46 y^(1/16)⌋`. With `L` fixed, every term of (12)
  still carries a negative power of `m`:
  * `mJ/H² ∝ m^(-1/4)`, `L/m`, `LJ/m ∝ m^(-1/2)`, `LH/m ∝ m^(-1/8)`, `P/m² ∝ m^(-1/2)`,
    `Q₄/m² ∝ m^(-1)`;
  * the side condition `28mJ ≤ H²` compares `m^(3/2)` with `m^(7/4)`.

  So (12) only has to be checked at `m = 2^512`, plus monotonicity. `width_error_probe.py`
  (mpmath, 60 digits) gives the left side of (12) as `2.931·10⁻⁴` at `R = 25/2` and
  `3.736·10⁻⁴` at `R = 1000` (bound `4·10⁻⁴`), falling to `5.7·10⁻¹⁰` at `m = 2^600`. The
  lower side is `1/50 − 2(σ/12 + 1000f) = 0.006666 > 4·10⁻⁴`. A fixed level also lets the
  accepted level-generic lemmas `leaf_count_of_level` and `fixed_card_le_of_level`
  (`Erdos530Gap103/Recorded.lean`) be used as they stand.
* **Record bound `f = 18·401/2^46 = 1.03·10⁻¹⁰`.** This is `fixed_card_le_of_level` with
  `ρ = 18/2^46`, as in `Erdos530Gap78/Refined.lean`. The paper has `32A/2^46`. The leaf count
  is `ρA(1 − log ρ)·m = 3.08·10⁻⁹·m`.
* **`α ≤ (1 + 52m^(-1/8))m`**, the accepted `card_le_of_few_additiveQuadruples`, instead of
  `(1 + 10⁻⁶)m`. Its hypothesis `|J| + 3e₄ ≤ 50m^(7/4)` holds for `|U| ≤ 401m` and
  `L = 2^46` once `m ≥ 2^188`. At `m ≥ 2^512` the bound `52m^(-1/8)` is below `10⁻¹⁸`.
* **Tilted tail, not bounded differences.** The Lean assemblies (`Erdos530Gap75/Assembly.lean`
  `large_sidon_probability_of_cover`) bound each leaf with `IndepTail`. The plan does the same,
  with tilt `101/100`.
* **Deletion `δ = 163/2000`** and host `M = ⌊N/(1 − δ − η)⌋`, `η = 10⁻⁹`, with the
  Hoeffding host bound of the earlier assemblies. The paper uses `q = (23/24)²` and the
  binomial mode. Here `1 − δ − η − (23/24)² = 9.72·10⁻⁵ > 0`, which gives
  `(23/25)√M < (24/25)√N`.
  * `tilt_probe.py` (mpmath, 50 digits) finds:
    * `κ − mean = 1.222·10⁻⁴`, against the paper's `1.3·10⁻⁴` at the slightly smaller `q`;
    * the worst vertex of the tilted bound over `x ∈ [1 − σ − f, 1 + 10⁻⁶]` with
      `λ = max(1/1000, min(σ, 1 − x))` is `−1.1865·10⁻⁶·m` at `x = 0.92`;
    * adding the leaf count and the cover count `coverLog/m = 1.8·10⁻⁴⁵` gives
      `−1.183·10⁻⁶·m` at `m = 2^512`.
  * Every tilt in `[1.001, 1.015]` works. At `1.02` the vertex `x = 1 + 10⁻⁶` turns positive.

These probes support the statements. They prove nothing in Lean; T1 needs its own exact
check (below).

## How the lemmas imply the target

This is checked by Lean in `Plan.lean`.

```
visible_gap_96 N hN =
  visible_gap_96_of_large N hN                                     -- T5 (uses T2, T3)
    (large_sidon_probability_96 cover96 indepTail_holds pair_tail_96  -- T4, A4, T1
      (host96_bounds N hN).2.2.1)                                  -- T2: 2^512 ≤ √M
```

The intended proofs of the intermediate lemmas follow the accepted 74/75 assembly.

* **A4 (`cover96`).** `𝒞 = (fingerprints96 M).image (extension M)`, built from A1–A3.
* **T4.**
  * The surviving Sidon set lies in some `C ∈ 𝒞`.
  * Its leaf (B1) records `F` with `|F| ≤ f·m`, and the rest lies in `U` and is independent
    in the terminal graph `G`.
  * If `α(G[U]) < seedSize − f·m`, the leaf contributes nothing: an induced subgraph has no
    larger independence number.
  * Otherwise:
    * B4 gives the upper bound on `α`;
    * W7, with B3's degree bound and the accepted census for the edge-free quadruples, gives
      `|U| < α + (25/2)λm` for every admissible `λ`;
    * `IndepTail` bounds the leaf.
  * The number of containers is A3 and the number of leaves per container is B2. Their
    product with the leaf bound is below `1/4` by T1.
* **T5.** `ell_lt_of_host` with T2 and T3, as in `visible_gap_75_of_large`.

## Reused unchanged (accepted)

* **`Erdos530Gap`:** `host`, `seedSize`, `fingerprintRate`, `coverLog`, `extension`,
  `exceptional`, `deletionLaw`, `deleted`, `containsSidon`, `card_le_of_few_additiveQuadruples`,
  `ell_lt_of_host`, `bernoulli_card_hoeffding`, `finite_union_bound`.
* **`Refinement`:** `follow`, `leaves`, `follows`, `follow_terminal_bounds`,
  `edge_degree_of_query_eq_none`.
* **`Erdos530Gap103`:** `leaves`, `adjacentPairs`, `edgeFreeQuadruples`, `leaf_census`,
  `leaf_count_of_level`, `fixed_card_le_of_level`.
* **`Erdos530Gap78`:** `IndepTail`, `indepTail_holds`.

Patterns to copy (accepted files whose proofs are ported with new numerals):

| New | Model |
|---|---|
| A1 | `Erdos530Gap103.exceptional_card_32` and `Initial{Weights,Numbers,Certificate,Row}.lean` (`R = 32`, `s = 62`) |
| A2 | `Erdos530Gap.exists_fingerprint_of_few_exceptions` (stated for `τ ≤ 1/100` and `96τm`) |
| A3 | `Erdos530Gap.fingerprint_count` |
| B1, B2 | `Erdos530Gap78/Refined.lean` (`ρL ≥ 18`, `ρ ≤ 1`) |
| B4 | `Erdos530Gap78.indepNum_le_of_quads` |
| W5a | `Erdos530Gap75/SeedLower.lean` (`integral_floor_sub`, `integral_gridWeight_floor`, mesh 16 → 12) |
| W5d | `Erdos530Gap75/GridCheck.lean`, `Erdos530Gap78/GridCheck.lean` (packed `Nat.rec` loops) |
| T1 | `Erdos530Gap75/Parameters512.lean` and `experiments/erdos530/upper-smaller-k3/tail75_check.py` |
| T2, T3, T5 | `Erdos530Gap75.host75_bounds`, `short_probability_75`, `visible_gap_75_of_large` |
| T4 | `Erdos530Gap75.large_sidon_probability_of_cover` |

## The lemmas

Estimates are agent turns (about one hour) for a member who knows the files named above.

| Brief | Lemma (`Plan.lean`) | Source | Deps | Estimate |
|---|---|---|---|---|
| A1-0 | certificate for the `2/25` row in the format of `InitialNumbers.lean` (Python) | large-deficit §4, `check.py` row `25/2` | — | 1–2 |
| A1 | `exceptional_card_96` — **proved**, [InitialRow.lean](InitialRow.lean) | large-deficit §§1–4 | A1-0 | 3–4 |
| A2 | `exists_fingerprint_96` — **proved**, [Fingerprint.lean](Fingerprint.lean) | large-deficit §5 | — (A1 as hypothesis) | 1–2 |
| A3 | `fingerprint_count_96` — **proved**, [Fingerprint.lean](Fingerprint.lean) | large-deficit §5 | — | 1 |
| A4 | `cover96` — **proved**, [Cover.lean](Cover.lean) | large-deficit §5 | A1–A3 | 1 |
| B1+B2 | `leaf96`, `leaf_count96` — **proved**, [Refined.lean](Refined.lean) | note §2 ¶1, §5 ¶1 | — | 1 (starter) |
| B3 | `leaf_degree96` — **proved**, [LeafDegree.lean](LeafDegree.lean) | note §2 ¶1 | — | 1 |
| B4 | `indepNum_le_96` — **proved**, [Refined.lean](Refined.lean) | note §5 (5) | — | < 1 (starter) |
| W1 | `rep_bounds` ((3), (4)) — **proved**, [RepBounds.lean](RepBounds.lean) | note §2 | — | 2 |
| W2 | `prog_bound` (`P`) — **proved**, [Progressions.lean](Progressions.lean) | note §2 | — | 1–2 |
| W3 | `distance_packing` ((7)) — **proved**, [Discard.lean](Discard.lean) (heavy list W3a in [HeavyPacking.lean](HeavyPacking.lean), common hits in [CommonHits.lean](CommonHits.lean)) | note §3, Lemma | W1 (`J`), W2 (`P`) as inputs | 4–6 |
| W4 | `energy_inequality` ((8)) — **proved**, [Energy.lean](Energy.lean) | note §3, last ¶ | — | 2 |
| W5 | `two_tent` (Lemma 4, (9)) — **proved**, [TwoTent.lean](TwoTent.lean) | note §4 | W5a–W5e | see below |
| W6 | `width_error_96` ((12) and the packing side conditions) — **proved**, [WidthError.lean](WidthError.lean) | note §5 | — | 1–2 |
| W7 | `graph_width_96` — **proved**, [Main96.lean](Main96.lean), from [Width.lean](Width.lean) (`graph_width_96_of_parts`, W3 and W5 as the hypotheses `DistancePacking96`, `TwoTent96`) | note §4 corollary, §5 | W1–W6, B4 | 2–3 |
| T1 | `pair_tail_96` — **proved**, [PairTail.lean](PairTail.lean) (`tail96_check.py`) | note §5, `tilt_probe.py` | — | 1–2 |
| T2, T3, T5 | `host96_bounds`, `short_probability_96`, `visible_gap_96_of_large` — **proved**, [Host.lean](Host.lean) | note §5 | — | 1 (starter) |
| T4 | `large_sidon_probability_96` — **proved**, [Main96.lean](Main96.lean), from [Large.lean](Large.lean) (`large_sidon_probability_96_of_width`, W7 as the hypothesis `GraphWidth96`) | note §5 | statement only | 2–3 |

**W5 is split into five briefs:**

* **W5a (rounding) is proved.** For a common uniform shift `v ∈ [0,1)`, `integral_gridW_floor`
  identifies the mean rounded weight of each pair with its two-tent weight. Atoms at either
  endpoint round to nodes in `[0,n]`. The theorem `two_tent_of_grid` derives (9) from the
  inequality on every grid centre. The theorem `two_tent_of_charges` takes (10) as its
  hypothesis, in the form that W5e will supply. [Rounding.lean](Rounding.lean)
* **W5b: the charge inequality** — **proved**, [Charge.lean](Charge.lean). `G` is positive
  semidefinite (box structure: the broad tent counts windows of length 72; the narrow tent is
  diagonal). Expanding `(v′ − c)ᵀG(v′ − c) ≥ 0` gives (9) from (10). In Lean:
  `gridW d = W96 (d/12)`, `gridForm n x y = Σ_{0≤j,k≤n} x_j y_k w_{j−k}`,
  `gridPot n c j = (Gc)_j`; `charge_inequality_of_energy` takes `u ≥ 0` on the nodes,
  `1 ≤ gridPot n c j + (25/4)·gridW (j − i)` for `0 ≤ j ≤ n` and
  `gridForm n c c ≤ n/12 − 2 − 1/50`, and gives
  `2Σu − n/12 + 2 + 1/50 ≤ gridForm n u u + (25/2)Σ_j gridW (j − i)·u_j`, for every `n` and `i`.
  1 turn.
* **W5c: the certificate (Python, first).** See the next section. 2–4 turns. *Done:*
  [grid-certificate-96](../../experiments/erdos530/grid-certificate-96/NOTES.md) uses box
  witnesses built from three shared profile types (826 integers, 4,833 checked cases, about 11
  kernel-minutes). W5b then uses its Lemma A (box form), and W5e its Lemma S (stretching).
* **W5d: the checker.** `ℕ`/`ℤ` only, together with `checker_spec`. 2 turns.
* **W5e: bridge and cut stretching.** The bridge to (10) for every case, plus cut stretching:
  inserting nodes of charge `1/12` at a cut preserves the old potentials, gives the new nodes
  potential one, and adds `1/12` of energy per node. This reduces every length to finitely
  many. 2–3 turns. *Lemma S done:* [Stretch.lean](Stretch.lean) states the integer box
  form of grid-certificate-96 §1 for arbitrary heights (`boxLHS`, `boxRHS`, `leftCut`,
  `rightCut`) and proves that stretching at a cut and reflection keep `boxRHS - boxLHS`
  (`boxSlack_stretch_both`, `boxLHS_reflect`).

**Total: about 35–50 turns.** The critical path is W5c → W5d → W5e → W7 → T4.
The remaining risks are the W5c certificate and the length of the W3 combinatorial argument.

### Notes on the statements

* **`hquads`** has the accepted shape `4·e₄ ≤ |C|(L³ + 8L²)` with `|C| ≤ 401m`. Since
  `L ≥ 3`, this gives `e₄ ≤ Q₄ = AmL³`, the quantity in (3), (7) and (12). `leaf_census` gives
  it at a leaf, as in `GraphSize96`.
* **W3** returns the surviving incidences `Good` with the two properties used by (8):
  * distances that are positive differences of `S` do not occur;
  * every other distance occurs at most twice.

  The `if 0 < diffCount S d then 0 else 2` form keeps W4 free of the isometry argument.
  Brief W3 may split further, into the heavy-map list (`b ≤ 2|B|/H`, closed under inverse)
  and the comparison count.
* **W4** is (8) with `D = D_bad` and `V` from W1. It uses `Σ_{d≥1} W(Rd/M) ≤ M/(2R)`, valid for
  `W96` because `W96` is even, nonnegative, decreasing on `[0, ∞)` and of integral one.
* **W5 (`two_tent`)** is (9) for the measure `w·Σ_{a∈S} δ_{y a}`, with `y` arbitrary (atoms
  may coincide) and `n ≥ 150`, so `R = n/12 ≥ 25/2`.
* **W7** takes any `λ ∈ [1/1000, 2/25]` with `α ≥ (1 − λ − f)m`. Its proof:
  * choose `R = ⌈12/λ⌉/12 ∈ [25/2, 1000]`, so `1 ≤ Rλ ≤ 1 + λ/12`;
  * let `S` be a maximum independent set, with `|S| ≤ 2m` by B4;
  * if the claim fails, take `|B| = ⌈sm/R⌉ ≤ 14m/R` outsiders;
  * W1, W2, W3 with `H = packScale m`, then W4 and W6, bound the left side of (8) above by
    `R + 4·10⁻⁴`;
  * the average of W5 over `B` bounds it below by `R + 1/50 − 2(σ/12 + 1000f)`.
* **T1** is numerics only. Brief T1 first writes `experiments/erdos530/plan-96/tail96_check.py`
  (exact rationals or 80-digit decimals, like `tail75_check.py`). It must cover every
  `m ≥ 2^512`, and the normalized cover count must be shown to decrease in `m`, as in
  `Parameters512.lean`.

## The two-tent certificate (W5c): size and the measured facts

The paper's checker (`upper-deletion-sharper/check.py`) certifies 254,581 reflected
centre/length cases (lengths `n′ ∈ [150, 1440]`, arms clipped at 720) in 23,035 blocks. Each
block has one charge vector of `n′ + 1` entries, in units of `1/(12·2^16)`.

**Measured by `measure_cert.py`.** That script replays `check_grid` with a copy of
`certify` that keeps the charges; the replay takes 19 s.

* 23,035 vectors, 17,023,621 entries.
* 16,779,158 entries differ from the unit charge `1/12`; 6,188,126 of these lie more than 144
  nodes from both ends and from the block's centres.
* Largest entry 147,785 (18 bits). Stored as decimal source this is about **119 MB**.
* By the 102/103 ratio (385 vectors of 769 entries took 40 kernel-minutes), the full
  certificate would take on the order of **38 kernel-hours**.

So, exactly as for A3b-0 of the 74/75 and 77/78 plans, **the published certificate cannot be
transcribed**. A compact witness scheme is needed first.

What makes one likely:

* **The slack is concentrated near the ends.** `slack_probe.py` records the energy slack
  `(n′/12 − 2 − 1/50) − cᵀGc` of every passing block.
  * The minimum is `0.00493` (at `n′ = 178`, centres 0–5), and every block with slack below
    `1.2` has its centres within 50 nodes of the left end.
  * Blocks with centres at 50–150 nodes have slack at least `1.232`. Beyond 150 nodes it is
    at least `1.3408`, with median `1.34` at every length range.
  * The tight cases are the 3,595 blocks with a centre near the end. The other 19,440 blocks
    have at least 61 times the margin `1/50` to spare.
* **The charges are local.** `localize_probe.py` takes three long cases
  (`(n′, centre) = (1440, 720), (1200, 500), (1000, 300)`). It resets every charge farther
  than `W` nodes from both ends and from the centre to `1/12` during the 28 iterations, then
  repairs upward. Both inequalities of (10) still hold, with energy slack (least of the
  three cases; single centres, not blocks, hence more slack than the blocks above):

  | `W` | 48 | 72 | 100 | 144 | 216–360 |
  |---|---|---|---|---|---|
  | slack | 0.498 | 1.11 | 1.99 | 2.09 | 2.17 |

  So a charge vector is, to within that slack, an end profile, a centre profile and a
  plateau of unit charges.
* **Cut stretching is already part of the proof.** In the paper, a plateau of unit charges
  of width `≥ 2·72` can be lengthened at no cost to (10) except `1/12` of energy per node.
  With local profiles, this can be applied to any plateau, not only at the midpoint of an
  arm of 720.

**Proposed scheme for W5c** (to be measured, not yet built):

* Witnesses are (left end profile, centre profile, right end profile) with half-widths of
  about 100–144, joined by unit plateaus.
* One shared triple should serve every case with both arms at least about 300, all lengths at
  once by W5e.
* Separate left-end-plus-centre profiles are needed for centres within about 300 nodes of an
  end, and full vectors only for `n′` below about 600.
* Rough count: a few hundred to a few thousand vectors of at most about 600 entries, i.e.
  **0.3–3 MB** and, by the same ratio, **15 minutes to 3 kernel-hours**.

The upper end is not acceptable. W5c must therefore measure the scheme before W5d starts.
Acceptance for W5c, as for A3b-0:

* every case `(n′, i)` of the paper's domain is covered, with an exact integer replay of
  both inequalities of (10) at margin `1/50`;
* the plateau/stretching rule used is stated so that W5e can prove it;
* data below 1 MB;
* estimated kernel time below 60 minutes.

If no scheme meets this, the fallback is to trade margin for size: use the slack above to
widen blocks, or use a coarser charge unit away from the ends. Report the best size found.

**The `2/25` row (A1-0) has a checked certificate.** At `R = 25/2`, `s = 2400`,
`Initial.row_facts` gives the nodal and energy bounds for the outer cover in the
format of Gap103's initial row. Its 65 centres × 130 nodes occupy 36,976 bytes.
The complete module took 4.66 seconds of profiled type checking. A separate exact
replay of the published five-tent row gives the squared margin 8702.905.
Continuous interpolation and the signed-collision bound give the exceptional-set estimate.
[Proof of A1](InitialRow.lean) · [Finite Lean input](InitialNumbers.lean) · [Margins and reproduction](../../experiments/erdos530/plan-96/initial-row/README.md)

## Not planned here

* Lemma 2, Lemma 3, (6), the crossover corollary, Proposition 5 (see above).
* The limsup `√(23/25)` of Theorem 1. It needs `q ↑ κ` with the limit argument, not a fixed
  `δ`.
* The paper's exact-size host and its binomial mode. The Hoeffding host suffices for 24/25.
* A threshold below `2^1024`. The left side of (12) grows quickly as `m` decreases. It is
  `2.9–3.7·10⁻⁴` at `m = 2^512`, while the lower side of the contradiction leaves
  `6.7·10⁻³`. A lower threshold would need new `L`, `H` and a new check, and it gains
  nothing for the target as stated.

## Briefs the operator can open as tasks

Each brief names its lemma in `Plan.lean`. Criteria for a Lean brief:

* the lemma's exact statement, copied from `Plan.lean`, is closed by an `example` through
  `import ErdosSwarm`;
* it is proved in a new file of `ErdosSwarm/Erdos530Gap96/` imported from `ErdosSwarm.lean`;
* `scripts/check.sh` passes, with no `sorry` and no `native_decide`;
* nothing goes into `Results.lean`;
* the proved lemma is removed from `Plan.lean`, which imports the new file.

First, a `Data.lean` should carry the definitions of `Plan.lean` (`sigma` … `W96`,
`fingerprints96`, `Cover96`, `PairTail96`). This is a starter brief **D0**, and every other
brief depends on it.

1. **D0** (starter): `Data.lean` with the definitions; `Plan.lean` imports it.
2. **B4** (starter), **B1+B2** (starter), **T2+T3+T5** (starter): copies with new numerals.
3. **W5c** (Python) and **A1-0** (Python): independent experiments; can start at once.
4. **W1**, **W2**, **W4**, **W5a**, **W5b**, **W6**, **B3**, **A2**, **A3**: independent of
   each other, after D0.
5. **T1** (`tail96_check.py`, then Lean); **T4** (statement only, the other lemmas as
   hypotheses).
6. **W3** after W1 and W2. It may split into W3a (heavy maps) and W3b (comparisons).
7. **W5d**, **W5e** after W5c is accepted; then **W5**. **A1** after A1-0, then **A4**.
8. **W7** after W1–W6; then `Main96.lean` exports `visible_gap_96` (the assembly in
   `Plan.lean`, with no `sorry`).
