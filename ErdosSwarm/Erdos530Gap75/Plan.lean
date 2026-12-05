import ErdosSwarm.Erdos530Gap75.Main75
import ErdosSwarm.Erdos530Gap78.Main78
import ErdosSwarm.Erdos530Gap75.Parameters512

/-!
# The remaining plan for the 74/75 upper bound at `N ≥ 2^512`

`Main75.lean` exports the two-stage cover `cover75` and the unconditional bound
`visible_gap_75_720` at `N ≥ 2^720`. Importing this plan also exposes those theorems
and their stage 1–2 inputs under their original names.

At the smaller threshold, `visible_gap_75_of_parts` still needs the three-pass cover
and its pair tail. The pair tail (C7 in `PLAN.md`) is proved in `Parameters512.lean`; the
one outstanding proof below, `three_pass_cover`, corresponds to C1–C6. Check the plan with
`lake env lean ErdosSwarm/Erdos530Gap75/Plan.lean` (one `sorry` warning).
-/

namespace ErdosSwarm.Erdos530Gap75

open ErdosSwarm.Erdos530Gap78 (indepTail_holds refined_count refined_leaf graphSize96_holds)

noncomputable section

set_option exponentiation.threshold 1024

/-- **C1–C6.** The three-pass cover: fingerprints, the heavy-map packing lemma and the
transcript count of `upper-threshold/NOTES.md` §§1–4 (not in Lean yet), with the final pass
closed by the same three inputs as `cover_of_inputs`. Split in `PLAN.md`. -/
theorem three_pass_cover {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75At512 := by
  sorry

/- **C7**, the pair tail `pair_tail_75_512 : PairTail75At512` at `m ≥ 2^256`
(`tail75_check.py`, second table: worst vertex plus `outerRate` plus the refined count is
`−4.1·10⁻⁹·m`), is proved in `Erdos530Gap75/Parameters512.lean`. -/

/- **C8**, the assembly `visible_gap_75_of_parts` at `N ≥ 2^512` (as
`visible_gap_75_720_of_parts`, with the host bounds and the short-host probability at the
smaller threshold), is proved in `Erdos530Gap75/Assembly.lean`. -/

/-- The three-pass cover, from the lemmas above. -/
theorem cover75At512 : Cover75At512 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact three_pass_cover (charging P) missing_energy (seed_lower_of_grid hP)

/-- **Target.** `ℓ(N) < (74/75)·√N` for every `N ≥ 2^512`. -/
theorem visible_gap_75 :
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  fun N hN =>
    visible_gap_75_of_parts cover75At512 indepTail_holds @refined_count @refined_leaf
      graphSize96_holds pair_tail_75_512 N hN

end

end ErdosSwarm.Erdos530Gap75
