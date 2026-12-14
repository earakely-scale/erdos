import ErdosSwarm

/-! Check S2 (`OuterCoverK`, t-25aa2667fe) of the Erdős #530 marginal plan through the root:
the outer cover at any target density `κ`, seed density `σ ∈ (0, κ)` and cap `A` with
`σ (A − σ − 1) > 2`, eventually in `M`, and its log count `o(√M)`. -/

open Filter Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap94 (Cover w firstCost outerCost)
open scoped Classical Topology

noncomputable section

-- The cover theorem, restated.
example {κ σ A : ℝ} (hσ : 0 < σ) (hσκ : σ < κ) (hA : 2 < σ * (A - σ - 1)) :
    ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * Real.sqrt M) (outerCost M) :=
  ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually hσ hσκ hA

-- The Tendsto lemma, restated.
example : Tendsto (fun M : ℕ => outerCost M / Real.sqrt M) atTop (𝓝 0) :=
  ErdosSwarm.Erdos530Marginal.OuterCoverK.outerCost_div_sqrt_tendsto

-- The body's margin `σ (A − 2) > 2` for `σ ≤ 1`.
example {κ σ A : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσκ : σ < κ) (hA : 2 < σ * (A - 2)) :
    ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * Real.sqrt M) (outerCost M) :=
  ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually' hσ hσ1 hσκ hA

-- The log count is Gap94's `outerCost`: K1's `firstCost` plus the first-level leaf count.
example (M : ℕ) : outerCost M = firstCost M +
    (72 * Real.sqrt M / w M ^ 2) * (1 + Real.log (Real.sqrt M) / 4) := rfl

-- In the form S4 (`LargeEventK`, t-fe0938d888) takes as its cover hypothesis, with
-- `cost = outerCost` and `m M = √M`.
example {κ σ A : ℝ} (hσ : 0 < σ) (hσκ : σ < κ) (hA : 2 < σ * (A - σ - 1)) :
    ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * ErdosSwarm.Erdos530Gap94.m M)
      (outerCost M) :=
  ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually hσ hσκ hA

-- Instance: the row of `OuterCover.lean` (`κ = 1024/10⁴`, `σ = 1/10`, `A = 24`) meets the
-- margin, `(1/10)(24 − 1/10 − 1) = 229/100 > 2`, and so does any `κ > 1/10` at cap `24`.
example : ∀ᶠ M in atTop,
    Cover M (seedSize M (1 - 1024 / 10000)) (24 * Real.sqrt M) (outerCost M) :=
  ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually (σ := 1 / 10) (by norm_num)
    (by norm_num) (by norm_num)

-- The loss constant at that row.
example : ErdosSwarm.Erdos530Marginal.OuterCoverK.lossConst (1 / 10) 24 =
    16 * (239 / 10) ^ 2 * (11 / 10) + 1218 * (239 / 10) + 12480 := by
  unfold ErdosSwarm.Erdos530Marginal.OuterCoverK.lossConst; norm_num

-- The pointwise bound behind the Tendsto lemma.
example {M : ℕ} (hm : ErdosSwarm.Erdos530Gap94.LargeHost M) :
    0 ≤ outerCost M ∧ outerCost M ≤ 1262 * w M ^ 15 :=
  ErdosSwarm.Erdos530Marginal.OuterCoverK.outerCost_le hm

/-- info: 'ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually

/-- info: 'ErdosSwarm.Erdos530Marginal.OuterCoverK.outerCost_div_sqrt_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.OuterCoverK.outerCost_div_sqrt_tendsto

/-- info: 'ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_cover_eventually'

/-- info: 'ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_leaf_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.OuterCoverK.outer_leaf_size

end
