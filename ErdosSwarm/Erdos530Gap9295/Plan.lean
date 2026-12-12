import ErdosSwarm

/-!
# Plan for `limsup ℓ(N)/√N < 0.9295` (Erdős #530, four-fifths split)

The proof is the 93/100 proof of `Erdos530Gap93` (slope2 §§1–6 with the threshold cover)
run at the four-fifths split of `experiments/erdos530/upper-slope-floor/NOTES.md` §2.1:
the energy certificate at gain `β = 2721/10000` for the lengths `n ≥ 300` (`R_min = 5/4`),
and the counting Lemma 2 with `ξ = 1/1024` for `4/5 ≤ b ≤ 1`. The radius mesh is `1/120`
(even lengths, `ρ = 1/240`), which gives `δ = (β - ρ²/R_min)/2 = 97951/720000`,
`q = 622049/720000` and `√q < 0.92949285`. The row is `m₀ = 2^240`,
`L₁ = 17·2^64`, `L = 2^44`, `η = 2·10⁻⁷`, `γ = 2·10⁻⁶`, `c = 0.929495`; its rational
conditions are checked by `experiments/erdos530/plan-9295/rows.py`.

`PLAN.md` gives the briefs, the reused Gap93 lemmas and the certificate measurement.
Everything that does not depend on the row constants is reused from Gap93 verbatim: the
kernel `K`/`W`, the transfer table `pay`, `localRow`, `rowCost`, `Shoulder`, the final
rules `FinalRules`, `IncidencePacking`, `GroupWindow`, `sampleCost` and `recordFrac`.
The row constants and the brief properties are in the root-imported `Data.lean`; proved
briefs are in root-imported modules beside it (`TransferBudget.lean`: E1′;
`LargeEvent.lean`: T4 from T1; `Rows.lean`: C0, G2′, W0′; `Width.lean`: W;
`FirstLeafSize.lean`: C1; `OuterCover.lean`: K1, C2; `Probability.lean`: T1, T2–T3, H1;
`StretchRows.lean`: G3′; `ContinuousLower.lean`: G4′–G5′).
The library root does not import this module. The open declaration below is the last
brief, `edge_rows`; the assembly from it (`visible_gap_9295_of_edge_rows`,
`limsup_lt_of_edge_rows`, with H2, H3 and the G1c′ coverage step) is in the root-imported
`Main9295.lean`, and the targets at the end apply it to `edge_rows`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory Filter ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap94 (Cover)
open ErdosSwarm.Erdos530Gap93 (Nodes rowCost Shoulder Thresholds leavesT FinalRules
  IncidencePacking GroupWindow sampleCost recordFrac capA capC survivors excess budgetLHS W
  localWeight)

noncomputable section

-- The row constants and the brief properties are in the root-imported `Data.lean`.

/- ## Briefs (open) -/

/-- G1′. The replay of the edge rows at `β = 2721/10000`, every even length `300 ≤ n ≤ 1536`
and the capped centers, with Gap93's decoder, lookup rows and record format
(`BoundaryReplay.checkEnds` with the new `limit`). -/
theorem edge_rows : EdgeRows := sorry

-- G3′ `stretch_rows` is proved in `Erdos530Gap9295/StretchRows.lean`.

-- G4′–G5′ `continuous_lower` is proved in `Erdos530Gap9295/ContinuousLower.lean`.

-- E1′ `transfer_budget` is proved in `Erdos530Gap9295/TransferBudget.lean`.

/- ## Briefs (proved) -/

-- W `finite_width` is `width_of_bounds` (`Erdos530Gap9295/Width.lean`) with G2′
-- `group_exclusion` and W0′ `width_row` (`Rows.lean`); from the edge rows it is
-- `finite_width_of_edge_rows` (`Main9295.lean`).

-- C1 `first_leaf_size` is proved in `Erdos530Gap9295/FirstLeafSize.lean`, and K1
-- `sample_cover` with C2 `outer_cover` in `Erdos530Gap9295/OuterCover.lean`.

-- T2–T3 `leaf_tail`, T1 `count_rate` and H1 `exact_size_mass` are proved in
-- `Erdos530Gap9295/Probability.lean`, and T4 (`large_event_of_count_rate`) in
-- `Erdos530Gap9295/LargeEvent.lean`.

-- H2 `host_bounds`, H3 `host_of_events` and the G1c′ coverage step `base_rows_of_edges` are
-- proved in `Erdos530Gap9295/Main9295.lean`.

/- ## Assembly (`Main9295.lean`) -/

/-- **The finite statement.** For every `N ≥ 2^480`, `ℓ(N) < 0.929495 √N`. -/
theorem visible_gap_9295 :
    ∀ N : ℕ, 2 ^ 480 ≤ N → (Erdos530FC.ell N : ℝ) < coeff * Real.sqrt N :=
  visible_gap_9295_of_edge_rows edge_rows

/-- The limsup bound from the finite statement. -/
theorem limsup_le :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ coeff :=
  limsup_le_of_edge_rows edge_rows

/-- **Target.** `limsup ℓ(N)/√N < 0.9295`. -/
theorem limsup_lt :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop < 9295 / 10000 :=
  limsup_lt_of_edge_rows edge_rows

end

end ErdosSwarm.Erdos530Gap9295
