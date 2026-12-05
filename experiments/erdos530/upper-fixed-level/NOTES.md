# Erdős #530, 74/75 at `N ≥ 2^512`: the one-pass fixed-level route to `Cover75At512`

**Verdict.** The route proposed by cx-north-wren (entry 12336) works, and no inequality
fails. One refinement of the accepted initial `5m` containers at the fixed level `l = 2^48`,
with the heavy threshold `1000·√m` and the Cauchy–Schwarz packing of heavy isometries, gives
`Cover75At512` for **every** `m = √M ≥ 2^256`. The count is `exp(1.0072·10⁻¹¹·m)`, a factor
139 below the allowed `outerRate = 1.4012·10⁻⁹`; the score error is `7.1·10⁻¹⁷` against the
grid slack `2·10⁻³`. The three-pass cover (briefs C1–C6 of
`ErdosSwarm/Erdos530Gap75/PLAN.md`) is not needed for `Cover75At512`.

**Status of the claims.**

* Theorem 1 below is **proved on paper** in this note. Its consequence `Cover75At512`
  (and F1–F5 of §6, which lead to it) is **Lean-checked**:
  `ErdosSwarm.Erdos530Gap75.cover75At512 : Cover75At512` and, for `N ≥ 2^512`,
  `ErdosSwarm.Erdos530Gap75.visible_gap_75 : ℓ(N) < (74/75)√N`, through `import ErdosSwarm`,
  with only `propext`, `Classical.choice` and `Quot.sound`
  ([Main512.lean](../../../ErdosSwarm/Erdos530Gap75/Main512.lean)). This is a bound on
  `ℓ(N)`; it is not the Formal Conjectures statement of problem 530.
* The sharper decimal of item 1, `log |𝒞| ≤ 1.0072·10⁻¹¹·m`, is **not** Lean-checked: it
  is **proved on paper** (Step 5 of §2 with (N9c) of §4) and checked by `check.py`. Lean's
  `fixed_count_le` (F4) proves only the outer bound of item 1,
  `coverLog(M, τ) + (90/2^48)(1 + log(2^48/18))·m ≤ outerRate·m`. It uses `log 2 ≤ 7/10` and
  passes through `(37888/256⁹ + 64/256³¹ + (90/2^48)(1 + 44·7/10))·m`, which is
  `1.016787…·10⁻¹¹·m`.
* Its numerical inequalities (N0)–(N10) are **computed** exactly (rational arithmetic) by
  [`check.py`](check.py); each is a bound that is monotone in `m`, argued in §4.
* **F1–F5 of §6 are Lean-checked.** F1, F3 and F4: the square-root incidence bound (from the
  packing lemma `packed_heavy_list_sqrt` of §3), the fixed-level cover from the outsider
  estimate, and its count for every `m ≥ 2^256`
  ([FixedLevel.lean](../../../ErdosSwarm/Erdos530Gap75/FixedLevel.lean)). F2 and F5: the
  outsider estimate `few_outsiders_fixed` and `fixed_level_cover`
  ([FixedCover.lean](../../../ErdosSwarm/Erdos530Gap75/FixedCover.lean)).
  [Statements.lean](Statements.lean) restates all five as `example`s closed by these
  theorems; it has no `sorry`.
* The Lean proof does not use `check.py`: it proves (N0)–(N10) in the forms it needs
  (for instance the score error as `1024·(1 + 2^63)·W(0)/√m ≤ 2/1000` for `√m ≥ 2^128`).

Notation: `M` is a natural number, `m = √M`, the host is `[1, M]`, `τ = 1/32`,
`k = ⌈(1 − τ)m⌉` (`seedSize M τ`), `K = 2999/500`, `s = 6997/1000`, `ε = 1/1250`,
`W(0) = 2929/700` for the kernel (1) of `upper-smaller-k3/NOTES.md`, `w = 32/m`,
`u_z = 32(z − 1/2)/M` (`coord M z`). Logarithms are natural.

## 1. The statement

**Theorem 1.** Let `P` be an allocation table for which the three inputs of the `K = 5.998`
cover hold: `Charging P`, `MissingEnergy`, `SeedLower P` (`Erdos530Gap75/Data.lean`). Let `M`
be a natural number with `m = √M ≥ 2^256`. Then there is a family `𝒞` of subsets of `[1, M]`
such that

1. `log |𝒞| ≤ coverLog(M, τ) + (90/2^48)(1 + log(2^48/18))·m ≤ 1.0072·10⁻¹¹·m
   ≤ outerRate·m`;
2. every member has fewer than `(1 − τ)m + 1 + (s + ε)τm = 1.18743125·m + 1` points, hence
   at most `(1 + Kτ)m = 1.1874375·m`;
3. every Sidon set `S ⊆ [1, M]` with `|S| ≥ k` is contained in a member.

In particular `Cover75At512` holds. The three inputs are Lean-checked for the published
table: `charging alloc32`, `missing_energy`, `seed_lower_of_grid gridLower_alloc32`
(`Erdos530Gap75/Main75.lean` uses exactly these for `cover75`).

Together with the accepted `pair_tail_75_512` (`Erdos530Gap75/Parameters512.lean`, task
t-4c243c885e, accepted at entry 12424) and the accepted `visible_gap_75_of_parts` with its accepted `Erdos530Gap78` inputs
(`indepTail_holds`, `refined_count`, `refined_leaf`, `graphSize96_holds`), this is the whole
of stage 3: `ℓ(N) < (74/75)√N` for `N ≥ 2^512` (`visible_gap_75` in `Main512.lean`).
`Cover75At512` asks only for the count of the outer family; the refined pairs and the tail
are in `PairTail75At512`.

## 2. Proof

The proof is that of the accepted two-stage cover
(`Erdos530Gap103.cover_of_outsider_bound`, `Erdos530Gap75.few_outsiders_of_inputs`) with two
changes: the refinement level is the constant `l = 2^48` instead of `⌈m^(1/8)⌉`, and the
incidence lemma uses the heavy threshold `H = 1000√m` instead of `18m^(3/4)`. Each step names
the accepted Lean statement it repeats, with its hypotheses.

**Step 1 (initial containers; unchanged).** Let `q = (3240000·log M/(τm))^(1/3)`
(`fingerprintRate M τ`), and let `𝓕` be the family of `T ⊆ [1, M]` with `|T| ≤ 2qm` whose
one-point extension `C(T) = {x ∈ [1, M] : T ∪ {x} Sidon}` has at most `5m` points
(`Erdos530Gap103.initialFamily`).

* `|𝓕| ≤ exp(coverLog(M, τ))`, `coverLog(M, τ) = (2qm + 1)·log M`, for `M ≥ 2`
  (`initial_count`: at most `M^(⌊2qm⌋ + 1)` sets of at most `⌊2qm⌋` points).
* If `m ≥ 10^14/τ²` and `S₀ ⊆ [1, M]` is Sidon with `|S₀| = k` exactly, some `T ∈ 𝓕` has
  `T ⊆ S₀` (`initial_cover`, from `exceptional_card_32`: `C(T) ⊆ S₀ ∪ E` with
  `|E| < 124τm`, so `|C(T)| < (1 − τ)m + 1 + 3.875m < 5m`).

Given a Sidon `S` with `|S| ≥ k`, take `S₀ ⊆ S` of size `k` and such a `T`. Then
`S ⊆ C(T)`, because `T ∪ {x} ⊆ S` is Sidon for `x ∈ S`. (N10) is `10^14/τ² ≤ 2^256`.

**Step 2 (one refinement at level `l = 2^48`).** Put `C = C(T)`, so `|C| ≤ 5m`, and run the
accepted five-rule refinement `follow C l S`. It ends with a recorded set `F`, a live set `U`
and a graph `G`. The following hold for every level `l ≥ 3` and every Sidon `S ⊆ C`:

* `S ⊆ F ∪ U ⊆ C`, `F ∩ U = ∅`, and `S ∩ U` is independent in `G` (`refinement_path`);
* `l·|F| ≤ 18·|C|` (`fixed_card_le_of_level` with `ρ = 18/l`), so `|F| ≤ 5ρm = 90m/2^48`
  (N3);
* the ordered adjacent pairs of `G` in `U` number at most `|C|·l ≤ 5lm`, and the edge-free
  additive quadruples of `U` at most `|C|(l³ + 8l²)/4 ≤ (5/4)(l³ + 8l²)m` (`leaf_census`);
* the leaf `(F, U, G)` is determined by `F` (`follow_fixed`), so the number of leaves of `C`
  is at most `exp(ρ|C|(1 − log ρ))` (`leaf_count_of_level`, needing `0 < ρ ≤ 1`,
  `18 ≤ ρl`).

The output container is `F ∪ U`.

**Step 3 (reduction to an outsider bound).** By (N4a), `|F| ≤ k`. Since
`S ⊆ F ∪ (S ∩ U)`, `|S ∩ U| ≥ k − |F|`; choose `S′ ⊆ S ∩ U` with `|S′| = k − |F|`. Then

* `S′` is Sidon and independent in `G`;
* `|S′| ≤ k < (1 − τ)m + 1 ≤ m` (N4c);
* `|S′| ≥ (1 − τ)m − 90m/2^48`, so the mass `|S′|·w ≥ 31 − 160ρ ≥ 31 − 10⁻⁵` (N4b);
* `|F ∪ U| = |F| + |S′| + |U∖S′| = k + |U∖S′|`.

This is `refined_size` of `Erdos530Gap103/Assembly.lean` with `ρ = 18/l` in place of
`160m^(-1/8)`. So it suffices to prove

> **(O)** `|U∖S′| < (s + ε)τm`,

because then `|F ∪ U| < (1 − τ)m + 1 + (s + ε)τm ≤ (1 + Kτ)m`; the last step is
`1 ≤ (K + 1 − s − ε)τm = m/160000` (N8). The rounding of `k` is paid here and nowhere else.

**Step 4 (the outsider bound (O)).** Suppose `|U∖S′| ≥ (s + ε)τm`.

*The pool.* Choose `B₀ ⊆ U∖S′` with `|B₀| = ⌈(s + ε)τm⌉ ≤ (s + ε)τm + 1 ≤ m/3` (N1). This
is `outsider_samples`.

*Packing.* Put `β = 1/3`, `h = 1000`, `H = h√m` (a real number; no rounding). By §3
(`packed_heavy_list_sqrt`) there
are a finite list `Λ` of integer isometries, closed under inverses, and `Z ⊆ B₀` with
`|Z| ≤ θm`, `θ = 2(βh/(h² − 2β))² = 2·10⁶/2999998² < 1/4000000` (N2a,b), such that every
isometry outside `Λ` sends fewer than `H` points of `B₀` into `S′`, and every point of
`B₀∖Z` is sent into `S′` by at most one member of `Λ`. Since `θ ≤ ετ` (N2c),
`|B₀∖Z| ≥ (s + ε)τm − θm ≥ sτm`, so there is `B ⊆ B₀∖Z` with `|B| = ⌈sτm⌉`; lightness and
uniqueness pass from `B₀` to `B` (`hits_mono`), as in `Erdos530Gap103.incidence`.

*Discard.* `Erdos530Gap103.discard`, applied to `U`, `S′`, `G`, `B`, `Λ`, `H` (hypotheses:
`S′ ⊆ U` Sidon and independent, `B ⊆ U∖S′`, `Λ` inverse-closed, lightness with strict `< H`,
uniqueness on `B`), gives a set `𝒫 ⊆ B × S′` of retained incidences and maps `g_x` such
that no length `|x − a|`, `(x, a) ∈ 𝒫`, is a difference of `S′`; a second retained incidence
of the same length as `(x, a)` is `(g_x(a), g_x(x))`; and the number `D` of discarded
incidences satisfies

    D ≤ (13/2 + 2H)·|adjacentPairs| + 48·|edgeFreeQuadruples|
          + |S′|·√(2|B|) + |B|·√(|S′| + |B|) + 2|B|.

With the census of step 2, `|S′| ≤ m`, `|B| ≤ m/3`, `√(2/3) ≤ 1` and `(1/3)√(4/3) ≤ 1`
(N6a):

    D ≤ (10hl + 2)·m^(3/2) + (65l/2 + 60(l³ + 8l²) + 2/3)·m ≤ 2^62·m^(3/2)      (N6b)

for `m ≥ 2^256`.

*The contradiction.* Write `b = |B|`, `n = |S′|`, `E = Σ_{a,a′∈S′} W(u_a − u_{a′})`,
`Q = missingWeight M S′` and `T_x = Σ_{a∈S′} score(u_x, u_a; g′_x)`, where `g′_x = g_x` if
`x` occurs in a repeated retained length and the identity otherwise (as in
`few_outsiders_of_inputs`; then the image of `u_x` under `g′_x` is the coordinate of a point
of the host, which is the last hypothesis of `SeedLower`).

* `SeedLower P` at each `x ∈ B` (mass `nw ≥ 31 − 10⁻⁵`, coordinates in `(0, 32)`):
  `32 + 2/1000 < w²E + 2sw·T_x`.
* `Charging P`: `Σ_{x∈B} T_x ≤ Q + W(0)·D`.
* `MissingEnergy`: `2Q + E ≤ M/32 + n·W(0)`.

Sum the first over `B` (`b ≥ 1`), and use `s ≤ bw` (as `b ≥ sτm`) with `Q + W(0)D ≥ 0`:

    b(32 + 2/1000) < b·w²E + 2sw(Q + W(0)D) ≤ b·w²(E + 2Q + 2W(0)D)
                   ≤ b·w²(M/32 + nW(0) + 2W(0)D) = b(32 + 1024·W(0)·(n + 2D)/m²)
                   ≤ b(32 + 1024·W(0)·(1/m + 2D/m²)).

By (N6b) and (N7), `1024·W(0)·(1/m + 2D/m²) ≤ 7.09·10⁻¹⁷ ≤ 2/1000`: a contradiction. This
proves (O). The margin is a factor `2.8·10¹³`.

**Step 5 (the family and its count).** Let `𝒞` consist of the sets `F ∪ U` over all leaves
of all `C(T)`, `T ∈ 𝓕`, that lie in `[1, M]` and have at most `(1 + Kτ)m` points. Steps 1–4
show that every Sidon `S` with `|S| ≥ k` lies in a member. Since `1 − log ρ > 0` and
`|C(T)| ≤ 5m`,

    log |𝒞| ≤ coverLog(M, τ) + 5ρ(1 − log ρ)·m,    5ρ(1 − log ρ) = (90/2^48)(1 + log(2^48/18)).

By (N9), the right side is at most `(8.03·10⁻¹⁸ + 1.00715·10⁻¹¹)·m ≤ outerRate·m`. ∎

## 3. Packing heavy isometries (upper-threshold §3, with a real threshold)

This is §3 of `upper-threshold/NOTES.md` up to its display (3), written with the real
threshold `H` in place of `⌈h√m⌉`. It is Lean-checked in
`Erdos530Gap75/HeavyPacking.lean`: `heavy_card_le` (the count, for an integer threshold),
`packed_heavy_list` (the list) and `packed_heavy_list_sqrt`, whose hypotheses are `0 < m`,
`0 ≤ β`, `0 < h`, `2β < h²`, `|B| ≤ βm` and whose conclusion is the one used in step 4:
`|Z| ≤ 2(βh/(h² − 2β))²·m`, inverse closure, `|hits| < h·√m` (real, strict) off the list,
uniqueness on `B∖Z`. In step 4 its `m` is `√M`.

Let `S` be a Sidon set, `B₀` a finite set, `b₀ = |B₀|`, and `H > 0` real with `H² > 2b₀`.
For an integer isometry `g(z) = ±z + c` let `hits(g) = {x ∈ B₀ : g(x) ∈ S}`, and call `g`
heavy if `|hits(g)| ≥ H`. Two distinct isometries share at most two hits
(`card_hits_inter_le_two`): one if they have the same sign (unique differences), two
otherwise (unique sums).

*Count.* Let `g_1, …, g_L` be distinct heavy maps, `n_i = |hits(g_i)|`, `N = Σ n_i ≥ LH`, and
`c_x` the number of `i` with `x ∈ hits(g_i)`. Then `Σ_x c_x = N` and
`Σ_x c_x² = N + Σ_{i≠j} |hits(g_i) ∩ hits(g_j)| ≤ N + 2L(L − 1)`. Cauchy–Schwarz on `B₀`
gives `N² ≤ b₀(N + 2L(L − 1))`, so `N ≤ b₀ + 2b₀L(L − 1)/N ≤ b₀ + 2b₀(L − 1)/H`, and with
`N ≥ LH`: `L(H − 2b₀/H) < b₀`, i.e. `L < b₀H/(H² − 2b₀)`. In particular the heavy maps are
finitely many. The bound increases with `b₀`; at `b₀ ≤ βm`, `H = h√m`, `h² > 2β` it is
`L ≤ (βh/(h² − 2β))·√m`.

*List.* Let `Λ` be the heavy maps and their inverses. If there are `j` heavy translations
and `r` heavy reflections (`j + r = L`), `Λ` has at most `2j` translations and `r`
reflections (a reflection is its own inverse). Let `Z` be the set of points of `B₀` lying in
`hits(g)` for two distinct `g ∈ Λ`. Counting pairs of listed maps with their intersection
bounds, `|Z| ≤ C(2j, 2) + C(r, 2) + 2·(2j·r) ≤ 2(j + r)² = 2L²` (N2d), so
`|Z| ≤ 2(βh/(h² − 2β))²·m = θm`. Every map outside `Λ` is not heavy, so it has fewer than
`H` hits; a point of `B₀∖Z` lies in `hits(g)` for at most one `g ∈ Λ`. ∎

No ceiling occurs: `discard` takes a real `H` with the strict hypothesis `|hits| < H`.

## 4. The numerical inequalities, and why they hold for every `m ≥ 2^256`

[`check.py`](check.py) verifies the following in exact rational arithmetic. Each left side
is a constant, or a sum of terms `c·m^(−a)` with `c ≥ 0`, `a > 0`; so the endpoint value at
`m = 2^256` bounds it for all larger `m`. Right sides are constants.

| | Inequality | Value at `m = 2^256` | Dependence on `m` |
|---|---|---|---|
| (N0) | `W(0) = 16/4 + (4 + 2/2 + 7/3 + 10/4 + 5/5 + 37/6 + 10/7)/100 = 2929/700` | exact | none |
| (N1) | `(s + ε)τ + 1/m ≤ 1/3` | `0.2186813` | `1/m` |
| (N2a) | `h² > 2β` | `10⁶ > 2/3` | none |
| (N2b) | `θ = 2·10⁶/2999998² < 1/4000000` | `2.222225·10⁻⁷` | none |
| (N2c) | `θ ≤ ετ` (and `≤ 16/9/18⁴`, the hypothesis of `outsider_samples`) | `2.5·10⁻⁵`, `1.69·10⁻⁵` | none |
| (N2d) | `C(2j,2) + C(r,2) + 4jr ≤ 2(j + r)²` | difference `j + r/2 + 3r²/2` | none |
| (N3) | `l ≥ 3`, `ρ = 18/l ∈ (0, 1]`, `ρl = 18` | `5ρ = 3.1974·10⁻¹³` | none |
| (N4a) | `5ρ ≤ 31/32` | | none |
| (N4b) | `160ρ ≤ 10⁻⁵` | `1.0232·10⁻¹¹` | none |
| (N4c) | `(31/32)m + 1 ≤ m` | | holds for `m ≥ 32` |
| (N6a) | `2/3 ≤ 1`, `4/27 ≤ 1` | | none |
| (N6b) | `(10hl + 2) + (65l/2 + 60(l³ + 8l²) + 2/3)/√m ≤ 2^62` | `2.8148·10¹⁸` | `m^(−1/2)` |
| (N7) | `1024·W(0)·(1/m + 2c₁/√m + 2c₂/m) ≤ 2/1000` | `7.0885·10⁻¹⁷` | `m^(−1)`, `m^(−1/2)` |
| (N8) | `(K + 1 − s − ε)τ·m = m/160000 ≥ 1` | | increasing |
| (N9a) | `3240000·32·64 ≤ 296³·256` | `6635520000 ≤ 6639190016` | none |
| (N9b) | `coverLog(M, τ)/m ≤ 37888·y⁻⁹ + 64·y⁻³¹ < 10⁻¹⁷`, `y = m^(1/32)` | `8.0231·10⁻¹⁸` | `y⁻⁹`, `y⁻³¹` |
| (N9c) | `(90/2^48)(1 + 48·log 2 − 4·log 2) < 1.03·10⁻¹¹` | `1.007146·10⁻¹¹` | none |
| (N9d) | (N9b) + (N9c) `≤ outerRate = 1.4012·10⁻⁹` | ratio `139.1` | decreasing |
| (N10) | `10^14/τ² ≤ m` | `1.024·10¹⁷` | increasing |

In (N7), `c₁ = 10hl + 2` and `c₂ = 65l/2 + 60(l³ + 8l²) + 2/3` are the coefficients of
(N6b): `D/m² ≤ c₁/√m + c₂/m ≤ 8.2718·10⁻²¹`.

**(N9b) in detail.** Let `y = m^(1/32) ≥ 2⁸`. From `log y ≤ y − 1 < y`,
`log M = 64·log y < 64y`. Hence `q³ = 3240000·32·log M/m < 3240000·32·64·y⁻³¹
≤ (3240000·32·64/256)·y⁻³⁰ ≤ 296³·y⁻³⁰` by (N9a), so `q ≤ 296·y⁻¹⁰`, and

    coverLog(M, τ)/m = 2q·log M + (log M)/m ≤ 2·296·64·y⁻⁹ + 64·y⁻³¹ ≤ 37888/2^72 + 64/2^248.

**(N9c) in detail.** `log(1/ρ) = 48·log 2 − log 18 ≤ 48·log 2 − 4·log 2` since `18 ≥ 16`.
The checker brackets `log 2` by the series `2·Σ (1/3)^(2j+1)/(2j + 1)` with its geometric
tail, and confirms `0.6931471803 < log 2 < 0.6931471808` (the bounds
`Real.log_two_gt_d9`, `Real.log_two_lt_d9`).

**Rounding.** `H` is real (§3). `l = 2^48` is an integer. `k = ⌈(1 − τ)m⌉` costs the `+1`
of (N8). `|B₀| = ⌈(s + ε)τm⌉` costs the `1/m` of (N1). `|B| = ⌈sτm⌉` only helps (`s ≤ bw`).

## 5. Comparison with the three-pass proof

Against `upper-threshold/NOTES.md` (the three-pass cover) and `upper-smaller-k3/NOTES.md` §4
(its use at `2^512`):

| upper-threshold | here |
|---|---|
| §1: resampled fingerprints, `H₀ = π(1 + log(m/π))`, `O₀ = 124/R + v` | the accepted Lean family: `coverLog(M, τ)`, containers `≤ 5m`. Its count is `≤ 8.1·10⁻¹⁸·m` at `m ≥ 2^256`, so §1's sharper sampling is not needed |
| §2: three passes with thresholds `D, P, T, V`, record bound (1), count (2) | one pass of the accepted five-rule run at level `l`: `l·#F ≤ 18·#C`, count by `leaf_count_of_level` |
| §3 (3): packing, `θ = 2(βh/(h² − 2β))²` | the same, with `β = 1/3`, `h = 1000` and a real threshold (§3 above) |
| §3 (4): `b_m` from `D, T, V` | the Lean form of the same count, `Erdos530Gap103.discard`, in terms of the census `5lm`, `(5/4)(l³ + 8l²)m` |
| §4, passes 1 and 2 (residuals `−0.028`, `−0.171`) | absent: containers of at most `5m` points and a pool of at most `m/3` outsiders are enough for the final test |
| §4, final pass (8), error `R²[W(0)/m + 2z(0)b_m]` | step 4: error `1024·W(0)·(1/m + 2D/m²)`, the form of `Erdos530Gap75/Cover.lean` (`score_sum_le`); k3 §4 has `< 2.62·10⁻²⁰` for its `b_m`, here `7.1·10⁻¹⁷` |
| §6: count over size tuples, (10)–(11), factors `(M + 1)³` | plain product of two counts; the factors `M + 1` are charged in `visible_gap_75_of_parts` |

Width: k3 §4 has `a = κ + O₃ + ξ < 1.187406386`; here `1.18743125 + 1/m`. Both are below
`1 + Kτ = 1.1874375`, which is what `Cover75At512` and `PairTail75At512` use. The difference
is `ε = 1/1250` against `θ + ξ`; it could be removed (take a pool of `⌈sτm⌉ + ⌊θm⌋`), and
nothing here needs it.

Count: k3 §4 states `log((M + 1)·T·pairs)/m < 1.4012·10⁻⁹` for the three-pass transcripts
together with the refined pairs. The outer family here costs `1.0072·10⁻¹¹`.

Why this was not available before (controls in `check.py`, exact, not part of the proof):

* (C2) at the level `⌈m^(1/8)⌉ = 2^32` of the two-stage cover the record rate
  `5ρ(1 + log(1/ρ))` is at least `4.13·10⁻⁷ > outerRate`: that level cannot meet the count
  at `m = 2^256` (PLAN.md, "Two thresholds").
* (C3) with the accepted `heavy_list` the exceptional set is small only for
  `H = 18m^(3/4)`, and then the term `2H·|E|` of the discard estimate at `l = 2^48` is
  `23.5 > 2/1000`. The `√m`-scale packing is what allows a large fixed level.
* (C1) at `m = 2^256` the bounds (N7) and (N9d) both hold for `l = 2^j` exactly when
  `41 ≤ j ≤ 76`; `j = 48` is well inside.

Not examined: whether the same route lowers the threshold below `2^512`. The outer count
would allow it, but `PairTail75At512` has its own terms (`refinedLog`, `52m^(-1/8)`).

## 6. Lean statements (all proved)

`ErdosSwarm.Erdos530Gap75.FixedLevel` exports F1–F5 through `import ErdosSwarm` (F1, F3, F4
in `FixedLevel.lean`; F2, F5 in `FixedCover.lean`). Running
`lake env lean experiments/erdos530/upper-fixed-level/Statements.lean` after `lake build`
checks the five statements below against these theorems and prints only the five
`#print axioms` reports (each `propext`, `Classical.choice`, `Quot.sound`). The list keeps
the proof sketches written before the Lean proofs; where the Lean proof differs, it says so.

* **F1** `incidence_sqrt` (small). For a Sidon set `S ⊆ U`, independent in `G`, with at most
  `m` points, and a pool `B₀ ⊆ U∖S` of at most `m/3` points: a set `Z ⊆ B₀` of at most
  `m/4000000` points such that every `B ⊆ B₀∖Z` has the conclusion of
  `Erdos530Gap103.incidence` with the discard count
  `(13/2 + 2000√m)·#adjacentPairs + 48·#edgeFreeQuadruples + 2m^(3/2) + (2/3)m`.
  Proof: the accepted `packed_heavy_list_sqrt` at `β = 1/3`, `h = 1000` (its example gives
  `|Z| < m/4000000`), `discard`, `hits_mono`; it is the proof of
  `Erdos530Gap103.incidence` without its `u = m^(1/8)` arithmetic.
* **F2** `few_outsiders_fixed : Charging A → MissingEnergy → SeedLower A → 2^256 ≤ √M →
  OutsiderBound48 M ((sCoef + eps)·tau·√M)` (medium). Proof: `few_outsiders_of_inputs` of
  `Erdos530Gap75/Cover.lean` line by line, with F1 for `incidence`; `outsider_samples`; the
  arithmetic (N1), (N4b), (N6), (N7). In Lean: with `r = √m ≥ 2^128`, the discard count is
  `D ≤ 2^62·r³`, the score error is `1024·(1 + 2^63)·W(0)/r ≤ 2/1000`, and the mass
  `31 − 10⁻⁵ ≤ 32|S|/m` comes directly from `(1 − τ − 90/2^48)m ≤ |S|`.
* **F3** `cover_of_outsider_bound48` (medium). From `OutsiderBound48 M b` and
  `(1 − τ)m + 1 + b ≤ width`: a family covering the Sidon sets of size `≥ k`, with members
  of size `≤ width` and log count `≤ coverLog M tau + (18/2^48)(5m)(1 − log(18/2^48))`.
  Proof: `cover_of_outsider_bound` and `refined_size` of `Erdos530Gap103/Assembly.lean` with
  `fixed_card_le_of_level`, `leaf_count_of_level`, `leaf_census`, `refinement_path` at
  `l = 2^48`. The Lean proof reuses the private `initial_count` and `initial_cover`.
  The fixed-level census and the live seed are handled by `fixed_leaf_size`.
* **F4** `fixed_count_le` (small). `coverLog M tau + (18/2^48)(5m)(1 − log(18/2^48)) ≤
  outerRate·m` for `m ≥ 2^256`. Proof: (N9a)–(N9d) with `Real.log_le_sub_one_of_pos`,
  `Real.log_two_lt_d9` and `y = m^(1/32)` (as in `scale_bounds_256` in
  `Parameters512.lean`). In Lean, `log 2 ≤ 7/10` stands in for the decimal of (N9c), so the
  intermediate coefficient is `1.016787…·10⁻¹¹`, not `1.0072·10⁻¹¹`; only `≤ outerRate·m`
  is Lean-checked.
* **F5** `fixed_level_cover : Charging P → MissingEnergy → SeedLower P → Cover75At512`, the
  type that `Plan.lean`'s `three_pass_cover` had. Derived from F2, F3, F4 and (N8).

`OutsiderBound48 M b` is `Erdos530Gap103.OutsiderBound` with the census of level `2^48`:
edges `≤ 5·2^48·m`, quadruples `≤ (5/4)(2^144 + 8·2^96)·m`, `|S| ≤ m`,
`(1 − τ − 90/2^48)m ≤ |S|`. F1 and F4 are independent; F2 needs F1; F3 is independent; F5
replaced `three_pass_cover`, which was the one `sorry` of `Plan.lean` (now a pointer), and
the root exports `cover75At512` and `visible_gap_75` from `Main512.lean`. This replaced the
briefs C0–C6 of PLAN.md.

## 7. Reproduction

From the repository root (Python 3.8+, standard library only; under one second):

    python3 -I experiments/erdos530/upper-fixed-level/check.py

Output ([`check.log`](check.log)):

~~~
(N0)  ok    W(0) = 2929/700 = 2929/700 (kernel_zero)
(L2)  ok    0.6931471803 < log 2 < 0.6931471808 (the bounds of Real.log_two_gt_d9 / lt_d9)
(N1)  ok    pool: (s+eps) tau + 1/m = 2.186812e-01 + 2^-256 <= 1/3
(N2a) ok    h^2 = 10^6 > 2 beta = 2/3
(N2b) ok    theta = 2 (beta h/(h^2 - 2 beta))^2 = 2*10^6/2999998^2 = 2.222225e-07 < 1/4000000
(N2c) ok    theta <= eps tau = 2.500000e-05 and <= 16/9/18^4 = 1.693509e-05 (hypothesis of outsider_samples)
(N2d) ok    C(2j,2) + C(r,2) + 4jr <= 2(j+r)^2 for 0 <= j, r < 60 (identity: difference = j + r/2 + 3r^2/2 >= 0)
(N3)  ok    l = 2^48 >= 3, rho = 18/2^48 in (0,1], rho l = 18; |F| <= 5 rho m = 3.197442e-13 m
(N4a) ok    |F| <= k:  5 rho <= 31/32
(N4b) ok    mass: 31 - 160 rho = 31 - 1.023182e-11 >= 31 - 10^-5
(N4c) ok    |S'| <= k < (31/32) m + 1 <= m
(N6a) ok    sqrt(2/3) <= 1 and (1/3) sqrt(4/3) <= 1 (squares compared)
(N6b) ok    D <= c1 m^(3/2) + c2 m <= 2^62 m^(3/2):  c1 = 2.814750e+18, c2 = 1.338045e+45, c1 + c2/2^128 = 2.814750e+18 <= 2^62 = 4.611686e+18
(N7)  ok    D/m^2 <= 8.271806e-21;  1024 W(0) (1/m + 2D/m^2) <= 7.088456e-17 <= 2/1000 (ratio 2.821489e+13)
(N8)  ok    (K + 1 - s - eps) tau = 1/160000 and m/160000 >= 1;  (1 - tau) + (s + eps) tau = 1.18743125, 1 + K tau = 1.1874375
(N9a) ok    3240000*32*64 = 6635520000 <= 296^3 * 256 = 6639190016  (fingerprintRate <= 296 y^-10, y = m^(1/32) >= 256)
(N9b) ok    coverLog(M, tau)/m <= 37888/2^72 + 64/2^248 = 8.023096e-18 < 10^-17
(N9c) ok    leaf rate 5 rho (1 + log(1/rho)) <= (90/2^48)(1 + 48 log2 - 4 log2) <= 1.007146e-11 < 1.03e-11
(N9d) ok    total log count per m <= 1.007146e-11 <= outerRate = 1.401200e-09 (ratio 1.391258e+02)
(N10) ok    10^14 / tau^2 = 1.024000e+17 <= 2^256

Controls at m = 2^256 (exact evaluations of the same bounds; not part of the proof):
  levels l = 2^j for which the bounds (N7) and (N9d) both hold: j = 41 .. 76
(C1)  ok    the passing levels form an interval containing j = 48
(C2)  ok    level 2^32 = m^(1/8): the record rate 5 rho (1 + log(1/rho)) is at least 4.131225e-07 > outerRate, so that level cannot meet the count
(C3)  ok    with H = 18 m^(3/4) the term 2H|E| of the estimate at l = 2^48 is 2.353661e+01 > 2/1000: the estimate (N7) needs the sqrt-scale packing

ALL 23 CHECKS PASSED
~~~

The comparison (N2d) is checked for `j, r < 60` and holds for all `j, r ≥ 0` by the identity
`2(j + r)² − [j(2j − 1) + r(r − 1)/2 + 4jr] = j + r/2 + 3r²/2`.

## Sources

The route (fixed level `2^48`, `H = ⌈1000√m⌉`, `|B₀| ≤ m/3`, the use of the generic
`discard`) is cx-north-wren's proposal, entries 12336 and 12339 of the swarm log; this note
verifies it and supplies the constants. The packing argument is §3 of
[`upper-threshold/NOTES.md`](../upper-threshold/NOTES.md); the final test is §1 of
[`upper-smaller-k3/NOTES.md`](../upper-smaller-k3/NOTES.md) as formalised in
`ErdosSwarm/Erdos530Gap75/Cover.lean`; the initial containers are the one-step extension
containers of Phal and Gemini's fingerprint method
([§4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)) as
formalised in `ErdosSwarm/Erdos530Gap103/Assembly.lean`. No literature beyond the offline
sources of those notes was consulted.
