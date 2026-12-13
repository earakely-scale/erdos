# Erdős #530 in Lean: the squared-marginal bound \(\ell(N)<\tfrac{41}{50}\sqrt N\) from \(2^{1024}\)

This plan formalizes the squared-marginal bound of [upper-push](../../experiments/erdos530/upper-push/NOTES.md). The bound was checked line by line in [VERIFY.md](../../experiments/erdos530/upper-push/VERIFY.md) and attacked in [REDTEAM.md](../../experiments/erdos530/upper-push/REDTEAM.md). [Plan.lean](Plan.lean) states the target with `Erdos530FC.ell` and derives it from the briefs below. The root-imported [Main82.lean](Main82.lean) (namespace `ErdosSwarm.Erdos530Marginal.Main82`) proves it, so `scripts/check.sh` audits it:

```lean
theorem visible_gap_82 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (41 / 50) * Real.sqrt N
```

H1 `exact_size_mass` proves that retaining each of \(64N\) points independently with probability \(1/64\) leaves exactly \(N\) points with probability at least \(1/(64N+1)\). The library root exports this theorem. [Host.lean](Host.lean)

**Lean-checked now:** the root export [Main82.lean](Main82.lean) proves `Main82.visible_gap_82` (the statement above) and `Main82.limsup_le` (\(\limsup_N\ell(N)/\sqrt N\le 41/50\), through `Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap`). It wires the briefs together and proves the host lemmas H2 `host_bounds` and H3 `host_of_events`, with a local `trim_survivors'`. Plan.lean restates the briefs and the target and proves them from Main82. L1 `squared_marginals` follows from L1d by [SquaredMarginals.lean](SquaredMarginals.lean) (`squared_marginals_of_threshold`, root-imported), and L1d `threshold_bound` follows from L1b and L1c by [ThresholdBound.lean](ThresholdBound.lean) (`threshold_bound_of_mean`, root-imported), and L1b `weighted_graph_mean` follows from L1a by [GraphMean.lean](GraphMean.lean) (`weighted_graph_mean_of_lowering`, root-imported). K `outer_cover` follows from [OuterCover.lean](OuterCover.lean) (`outer_cover_of_host`, root-imported). L1a `weighted_lowering` is proved in [Lowering.lean](Lowering.lean), L1c `bern_thin` in [Thin.lean](Thin.lean) and B `terminal_budget` in [TerminalBudget.lean](TerminalBudget.lean) (all root-imported), so Plan.lean no longer states them. The row constants (`kappa`, `eps`, `m`, `LargeHost`, `target`) and K's `outerCost` are in [Row.lean](Row.lean). The Lemma 1 definitions (`bern`, `alphaW`, `coverW`, `Selection`, `marg`, `dq`) are in [Defs.lean](Defs.lean), which Plan.lean imports through the root. Every row of the briefs table is done, so Plan.lean has no `sorry`: `visible_gap_82` (\(\ell(N)<(41/50)\sqrt N\) for \(N\ge2^{1024}\)) is Lean-checked, and the root exports it as `Main82.visible_gap_82`. **Paper:** upper-push, Lemmas 1–2 and "Explicit finite rows". **Computation:** `check.py`, `finite.py` and `marginals.py` in upper-push. The library root imports Main82.lean but not Plan.lean. The fixture [CheckMain82.lean](../../experiments/erdos530/upper-push/CheckMain82.lean) restates both exports through the root and pins their axioms.

## Which target and why

The row is the retention \(q=1/64\), which is deletion \(\delta=63/64\), with host \([1,\lfloor N/q\rfloor]=[1,64N]\). Its limit coefficient is \(\sqrt{(2+q^3)/3}<0.81650\). The constants are:

| Constant | Value | Check |
|---|---|---|
| \(\sqrt{d(q)}\), with \(d(q)=q(2+q^3)/3\) | 0.10206217 | |
| target \(k\) (`kappa`) | \(1024/10000\) | \(k^2=0.01048576<(41/50)^2q=0.01050625\), so \(k/\sqrt q=0.8192\le 41/50\) (`host_bounds`) |
| room \(k-(1+\epsilon)\sqrt{d(q)}\) | \(3.38\cdot10^{-4}\) | so the gap \(g=3\cdot10^{-4}\) leaves room for the record \(12A/w^2<10^{-17}\) |
| tail rate \(2g^2/A\), with \(A=24\) | \(7.5\cdot10^{-9}\) per \(m\) | against the normalized log count \(<1.2\cdot10^{-15}\) of `finite.py` |
| threshold | \(N\ge2^{1024}\), so \(m=\sqrt M=8\sqrt N\ge2^{515}\) | `finite.py` holds for every \(m\ge2^{512}\) |

**Why \(41/50\) at \(q=1/64\) rather than \(17/20\) at \(q=1/2\):**

- Every new brief is stated for a general retention \(b\). Only `delta`, `kappa` and the gap depend on the row, so both targets cost the same.
- \(41/50\) is the better headline, and its room \(3.4\cdot10^{-4}m\) is over 1,300 times the published row's \(g=2.5\cdot10^{-7}\).
- \(17/20\) also works: \(\sqrt{d(1/2)}=0.595119<0.85/\sqrt2=0.601041\).
- The host \([1,64N]\) breaks the assumption \(M\le2N\) in `Erdos530Gap.trim_survivors`. Plan.lean proves `trim_survivors'` without it. `ell_lt_of_host` needs no host bound.
- \(0.82\) is the smallest two-digit constant above \(0.81650\). A three-digit target such as \(0.817\) would leave only \(0.817\sqrt q-\sqrt{d}\approx6\cdot10^{-5}\), which still fits, but is not a clean headline.

## Accepted Lean that carries over

| Role | Accepted declarations | Used in |
|---|---|---|
| Erdős–Gallai witness | `Erdos530Gap.exists_vertexCover_kernel` ([Kernel.lean](../Erdos530Gap/Kernel.lean)), `card_cover_lowering_le`, `vertexCoverNum_le_induce_compl_add_one` ([CoverDeletion.lean](../Erdos530Gap/CoverDeletion.lean)), `indepNum_add_vertexCoverNum` ([DeletionKernel.lean](../Erdos530Gap/DeletionKernel.lean)) | L1a, on the blow-up graph |
| Derivative argument | `cover_moment_le` ([GraphMoment.lean](../Erdos530Gap/GraphMoment.lean)): \(t\,g'(t)\) as a finite Bernoulli sum. L1b is its linear version | L1b |
| Retention law | `deletionLaw`, `deleted`, `Mask` ([Gap/Data.lean](../Erdos530Gap/Data.lean)), `Erdos530Gap78.prob_retained_eq` ([IndepTail.lean](../Erdos530Gap78/IndepTail.lean)) | T4, moving from `deletionLaw` to `bern` |
| Outer cover templates | Gap94 `seed_facts`, `graph_records`, `first_cover_of`, `small_subsets_card`, `outer_leaf_size`, `first_leaf_count`, `outer_cover_of_parts`, `Cover`; Gap103 `fixed_card_le_of_level`, `leaf_count_of_level` | K, re-run at seed density \(1/10\) |
| Final refinement | Gap93 `final_rules` (`FinalRules`: path, record, replay, degree, reps, quadruples, progressions), `leavesT`, `Thresholds.final` ([FinalRules.lean](../Erdos530Gap93/FinalRules.lean)) | B, T4 |
| Distance packing for every independent set | Gap93 `incidence_packing` ([IncidencePacking.lean](../Erdos530Gap93/IncidencePacking.lean)), Gap94 `mapped_packing`, `Matched`, `excessBound_le` | B, L2a |
| Sliding window | Gap93 `GroupWindowProof.window_ineq`, `GroupWindowProof.fiber_card_le_two`, `GroupWindowProof.card_dist_eq` ([GroupWindow.lean](../Erdos530Gap93/GroupWindow.lean)), `excess` ([Data.lean](../Erdos530Gap93/Data.lean)) | L2, L2a |
| Exact-size host | [Gap94 `exact_size_mass`](../Erdos530Gap94/Probability.lean), [Gap9295 `exact_size_mass` and its general form `exact_size_mass_of_lt_one`](../Erdos530Gap9295/Probability.lean), `trim_survivors`, `ell_lt_of_host` ([Assembly.lean](../Erdos530Gap/Assembly.lean)) | H1–H3 |

Nothing from the slope route is used: no energy certificate (`EdgeRows`, GridData, Mid, ProgressionRows, EdgeReplay), no transfer budget, no continuous lower bound, no width row and no tilt. The accepted tail `IndepTail` (graph exponential moment) cannot see the marginals, so concentration is new (brief C).

## New briefs

The briefs are stated in [Plan.lean](Plan.lean). `bern U b f` is the Bernoulli(\(b\)) expectation as a finite sum over `U.powerset`. `alphaW`/`coverW` are the weighted independence and cover numbers, with weights in \(\mathbb N\), and `marg U b sel v` is \(p_v\). Estimates are in member turns.

| Brief | Statement | Route | Est. |
|---|---|---|---|
| L1a `weighted_lowering` (done: Lowering.lean, a weighted witness proved directly on `Finset ℕ`: `exists_weight_kernel`) | \(\sum_{v\in T}[\tau_w(T)-\tau_w(T-v)]\le2\tau_w(T)\) | Blow \(v\) up into \(w_v\) copies (`Σ v, Fin (w v)`). Class-closed maximum independent sets give \(\alpha=\alpha_w,\ \tau=\tau_w\). Apply `exists_vertexCover_kernel` to the blow-up. Deleting the class of \(v\) lowers \(\tau_w\) by at most its copies in the witness. | 2 |
| L1b `weighted_graph_mean` (done from L1a: `weighted_graph_mean_of_lowering`) | \(\mathbb E\alpha_w(G_b)\le b^2\alpha_w(G)+b(1-b)w(U)\) | \(F(b)=\mathbb E\tau_w(G_b)\) is a polynomial. \(bF'(b)=\mathbb E\sum_v[\tau_w(J)-\tau_w(J-v)]\le2F(b)\) by L1a, so \(F/b^2\) decreases. Then take complements. | 2 |
| L1c `bern_thin` (done: [Thin.lean](Thin.lean)) | Bernoulli(\(c\)) inside Bernoulli(\(a\)) is Bernoulli(\(ac\)) | Regroup the binomial sums over \(T\supseteq S\) | 1 |
| L1d `threshold_bound` (done from L1b and L1c: `threshold_bound_of_mean`) | (4): \(\sum_vw_v(p_v-u)_+\le(1-u/q)^2\alpha_w(G)\) for \(0\le u\le q(1-q)\) | Two-stage mean \(\sum w_vp_v\le a^2\alpha_w+q(1-a)w(U)\) from L1b, L1c and \(w(\mathrm{sel}\,S)\le\alpha_w(G[S])\). Then use the weights \(w_v\mathbf 1_{p_v>u}\) with \(a=1-u/q\). | 1–2 |
| L1 `squared_marginals` (done from L1d: `squared_marginals_of_threshold`) | Lemma 1, (3): \(\sum w_vp_v^2\le d(q)\alpha_w(G)\) | Integrate L1d over \(u\in[0,h]\) and add \((q-h)\) times L1d at \(u=h\). This uses the identities \(2\int_0^h(p-u)_+du+(q-h)(p-h)_+=p^2+(p-h)_+(q-p)\) and \(2\int_0^h(1-u/q)^2du+(q-h)(1-h/q)^2=d(q)\). | 1–2 |
| L2a [`endpoint_weight`](EndpointWeight.lean) (done) | (6): \(\alpha_w(G)\le2\lvert A_0\rvert+2V+D\) for the endpoint weights | Bound each independent seed separately. Keep one internal pair per seed distance, and at most two matched cross incidences per other distance (`Matched`, `GroupWindowProof.fiber_card_le_two`). | 1–2 |
| L2 `marginal_window` (done from L1 and L2a: [`marginal_window_of_sq`](MarginalWindow.lean)) | Lemma 2, (5) | Set \(s_v=p_v/\sqrt{d}\) and \(A_0=\{R>1\}\). AM–GM, L1 with the endpoint weights and L2a give \(2\sum(R-1)_+\le2V+D\). L1 with unit weights gives \(\sum s_v^2\le\lvert U\rvert\). Finish with `GroupWindowProof.window_ineq` at a natural width \(W\). | 2 |
| C `bounded_differences` (done: [BoundedDifferences.lean](BoundedDifferences.lean), Markov at \(s=4t/\lvert U\rvert\) on the C1 moment bound `bounded_differences_mgf` of [BoundedDifferencesMGF.lean](BoundedDifferencesMGF.lean), proved by induction on \(\lvert U\rvert\) with Hoeffding's lemma) | \(P[f\ge\mathbb Ef+t]\le e^{-2t^2/\lvert U\rvert}\) for \(f\) that is 1-Lipschitz under adding or removing a site | Doob martingale over the sites of `U`. Mathlib has Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) and Azuma–Hoeffding (`measure_sum_ge_le_of_hasCondSubgaussianMGF`). Alternatively, induct on \(\lvert U\rvert\) over finite sums. | 2–4 |
| K `outer_cover` (done: [OuterCover.lean](OuterCover.lean), `outer_cover_of_host`: K1 `first_cover_ge`, K2 `outer_leaf_size_24` with \(\lvert S\rvert=\lceil m/10\rceil\), \(\lvert B\rvert=\lceil 22m\rceil\), \(J=2\), \(H=w^{10}\), K3 `outer_cost_le`) | `Cover M (target M) (24 m) (outerCost M)` | Re-run Gap94 S1–S3 and C1–C2 at seed density \(1/10\) with cap \(A=24\). The constants are the "first two reductions" and "outsiders" assertions of `finite.py`. | 2–3 |
| B `terminal_budget` (done: [TerminalBudget.lean](TerminalBudget.lean), \(V=2(\lvert U\rvert+3Q_4)\) by `excess_le_quadruples`, \(D=\)`loss4` at \(K=2,\ J=32L^2+8L,\ H=\mu^6\) with \(\mu=m^{1/8}\), total \(\le145\mu^{15}\)) | Each final leaf at \(L=\lceil m^{1/8}\rceil\) of a \(24m\) container has `TerminalPacking` with \((\lvert U\rvert+2V+D)/M<\epsilon^2\) and record \(\le12A/w^2\cdot m\) | `final_rules` and `incidence_packing` with \(H=m^{3/4}\), plus \(V\le4Q_4\). The arithmetic is the `discard` assertion of `finite.py`. | 2 |
| T4 `large_event` (proved from the cover and terminal budget) | \(P[\text{a target survives}]<1/(M+1)\) | Apply the rounded marginal window and `indep_tail_of_marginals` to each leaf, then sum using `leaf_count_cost`. [LargeEvent.lean](LargeEvent.lean) | 2–3 |
| H1 `exact_size_mass` (done) | the exact-size mass at \(M=64N\) | Apply Gap9295's `exact_size_mass_of_lt_one` at \(\delta=63/64\). [Host.lean](Host.lean) | — |

The total is about 19–27 member-turns. L1a–L1, L2a–L2, C, K and B are independent, so five members can work at once. L1a, L1c and C are suitable newcomer tasks: they are pure combinatorics and probability, with no #530 data.

Notes for the briefs:

- **Natural weights suffice.** Lemma 2 needs only the endpoint weights and unit weights. The threshold weights \(w_v\mathbf 1_{p_v>u}\) stay natural, so the paper's scaling and continuity step for real weights is not needed.
- **The selection rule** is any fixed choice of maximum independent set, for example `Classical.choose`. Ties don't matter, because L1 holds for every selection.
- **`outerCost`** is the \(m^{7/8}\) part of the transcript bound, upper-slope §5 (12), at \(A=24\). T4 counts the final leaves again. The rate \(2g^2/A=7.5\cdot10^{-9}\) leaves a margin of more than \(10^6\) times the normalized cost \(1.2\cdot10^{-15}\).

## T4. The probability of a surviving target

Put \(m=\sqrt M\), \(q=1/64\), and \(W=\lceil\epsilon M\rceil\). Since \(m\ge 2^{512}\), we have \(1\le\epsilon M\) and hence \(\epsilon M\le W\le 2\epsilon M\). For a leaf with \(B=|U|+2V+D<\epsilon^2 M\), this gives \(B/W\le\epsilon\). Substitution into the marginal window gives the following bound for every selection rule, including one that selects a maximum independent set.

\[
  \Bigl(\sum_{v\in U}p_v\Bigr)^2
  \le d(q)(1+2\epsilon)(1+\epsilon)M
  \le (0.10207\,m)^2 .
\]

The final refinement path sends each surviving Sidon target to a leaf in its outer container. Removing that leaf’s fixed record leaves an independent set of surviving live vertices. The record fraction is at most \(288/m^{1/8}\le 10^{-5}\). Thus a target of size \(\lceil 0.1024\,m\rceil\) forces the live independence number to reach at least \((0.10207+g)m\) for \(g=3/10000\). With \(|U|\le24m\), the deletion-law bound gives a probability at most \(\exp(-2g^2m/24)=\exp(-3m/400000000)\) for each leaf. [Single-leaf bound](IndepTail.lean)

For a nonempty cover, choose a container with the largest number of leaves. Multiplying this count by the common leaf probability and the bound \(\exp(\mathrm{outerCost}(M))\) on the number of containers gives a strict upper bound of \(1/(M+1)\) by `leaf_count_cost`. An empty cover gives probability zero. This is the finite union over the actual containers and their final leaves. [Leaf-count estimate](LeafCount.lean) · [Lean assembly](LargeEvent.lean) · [Phal and Gemini, §5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Size compared with Gap93

| Route | Lean modules | Lean lines | Certificate |
|---|---:|---:|---|
| Gap93 (0.93) | 242 | 24,030 | 516,096 kernel-replayed shift intervals plus progression and mid shards. Its `check.sh` builds take hours of kernel time. |
| Gap9295 (0.9295, in progress) | 507 | 31,727 | 16 edge-row shards of about 80,000 intervals each, plus odd capped rows |
| Squared marginal (this plan) | about 12 | about 3,000–5,000 (estimate) | none: every brief is a general lemma or a rational inequality |

This route replaces the whole certificate pipeline (generators, shards and replays) with general lemmas, and its modules build in minutes. Every brief (L1, L2, C, K, B and T4) is done, and the root export is [Main82.lean](Main82.lean). The outer cover reuses the Gap94 covering steps at the new target density.
