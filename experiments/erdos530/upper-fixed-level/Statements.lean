import ErdosSwarm

/-!
# The remaining outsider estimate for the fixed-level cover

The root import supplies F1, F3, F4 and `OutsiderBound48` from
`ErdosSwarm/Erdos530Gap75/FixedLevel.lean`. F5 below uses the single open estimate F2.
To check the composition after `lake build`, run

    lake env lean experiments/erdos530/upper-fixed-level/Statements.lean

Lean reports one placeholder warning for F2.
-/

namespace ErdosSwarm.Erdos530Gap75.FixedLevel

open ErdosSwarm.Erdos530Gap103 (tau)

set_option exponentiation.threshold 1024

/-- **F2.** The outsider bound (NOTES §2 step 4): `few_outsiders_of_inputs` of `Cover.lean`
with F1 in place of `Erdos530Gap103.incidence`; arithmetic (N1), (N2), (N4), (N6), (N7). -/
theorem few_outsiders_fixed {A : Allocation} (hcharge : Charging A) (henergy : MissingEnergy)
    (hlow : SeedLower A) {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    OutsiderBound48 M ((sCoef + eps) * tau * Real.sqrt M) := by
  sorry

/-- **F5.** Theorem 1 of the note, with the statement of `Plan.lean`'s `three_pass_cover`.
F3 and F4 are proved in `FixedLevel.lean`. The remaining input is F2 above. -/
theorem fixed_level_cover {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75At512 := by
  intro M hm
  obtain ⟨𝒞, hcount, hsize, hcover⟩ := cover_of_outsider_bound48
    (few_outsiders_fixed hch hen hlow hm)
    (width := (1 + K * tau) * Real.sqrt M) (by
      norm_num [K, sCoef, eps, tau, Erdos530Gap103.tau]
      linarith only [hm]) hm
  exact ⟨𝒞, hcount.trans (Real.exp_le_exp.mpr (fixed_count_le hm)), hsize, hcover⟩

end ErdosSwarm.Erdos530Gap75.FixedLevel
