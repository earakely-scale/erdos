import ErdosSwarm

/-!
# Plan for the 93/100 row of Erdős #530 at 2^332

Interfaces for the proof in `experiments/erdos530/upper-slope2/NOTES.md` (§§1–6), which
uses the cover and refinements of `experiments/erdos530/upper-slope-threshold/NOTES.md`.
`PLAN.md` gives the briefs, the reused Gap94 lemmas and the certificate measurement.
The definitions are in the root-imported `RowParameters.lean` and `Data.lean`; proved briefs
are in root-imported modules beside them (`WidthRow.lean`: W0′; `Rows.lean`: C0, G2′;
`Rules.lean`: R0; `Probability.lean`: T1, T2, T3, H1; `GroupWindow.lean`: G2;
`FirstLeafSize.lean`: C1; `OuterCover.lean`: C2; `Width.lean`: W;
`IncidencePacking.lean`: P4; `SampleCover.lean`: K1;
`ContinuousLower.lean`: G4′–G5′; `TransferBudget.lean`: E1′).
The assembly from the edge rows, `visible_gap_93_of_edge_rows`, is in `Main93.lean`.
Threshold Lemma 5 (R1–R2) is proved in `FinalRules.lean`.
This standalone module has no open obligations: `edge_rows` cites `Final93.lean`, which
proves it from the per-length replays. The library root does not import this module.
The last proof below assembles the plan.
G3′ `stretch_rows` is proved in the root-imported `StretchRows.lean`.
T4 `large_event` is proved in the root-imported `LargeEvent.lean`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces advance chooseQuery active steps follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

-- K1 `sample_cover` is proved in `Erdos530Gap93/SampleCover.lean`.

/- R0, `followT_ordinary : followT C (Thresholds.ordinary l) I = follow C l I`, is proved in the
root-imported `Rules.lean`, against the definitions in `Data.lean`. -/

-- R1–R2 `final_rules` is proved in `Erdos530Gap93/FinalRules.lean`.

-- P4 `incidence_packing` is proved in `Erdos530Gap93/IncidencePacking.lean`.

-- G2 `group_window` is proved in `Erdos530Gap93/GroupWindow.lean`.

-- E1′ `transfer_budget` is proved in `Erdos530Gap93/TransferBudget.lean`.

/-- G1a′–G1c′. The packed Lean decoder, its soundness to the integer form of (6) with
`p_j ≤ 2^16 (Tc)_j < p_j + 5`, and the sharded replay of the 516,096 shift intervals.
Proved in the root-imported `Final93.lean` from the per-length replays. -/
theorem edge_rows : EdgeRows := Final93.edge_rows

-- G1c′ coverage (`base_rows_of_edges`), H2 `host_bounds`, H3 `host_of_events`, `outer_cover` and
-- `finite_width_of_edge_rows` are proved in `Erdos530Gap93/Main93.lean`.

-- G3′ `stretch_rows` is proved in `Erdos530Gap93/StretchRows.lean`.

-- G4′–G5′ `continuous_lower` is proved in `Erdos530Gap93/ContinuousLower.lean`.

-- C1 `first_leaf_size` is proved in `Erdos530Gap93/FirstLeafSize.lean`.

-- C2 `outer_cover_of_parts` is proved in `Erdos530Gap93/OuterCover.lean`.

-- W `width_of_bounds` (Lemma 7) is proved in `Erdos530Gap93/Width.lean`.

-- T1 `count_rate`, T2 `tilt_rate` and T3 `leaf_tail` are proved in
-- `Erdos530Gap93/Probability.lean`.

-- T4 `large_event` is proved in `Erdos530Gap93/LargeEvent.lean`.

-- H1 `exact_size_mass` is proved in `Erdos530Gap93/Probability.lean`.

/-- Assembly of the bound (`Main93.lean`) from the edge rows. -/
theorem visible_gap_93 :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N :=
  visible_gap_93_of_edge_rows edge_rows

end

end ErdosSwarm.Erdos530Gap93
