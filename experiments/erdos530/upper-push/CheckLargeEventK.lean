import ErdosSwarm

/-! Check S4 (t-fe0938d888), the large event at retention `1/K`, through the root. -/

namespace ErdosSwarm.Erdos530Marginal.LargeEventK

open Filter Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical Topology

-- S4 at retention `1/K`: the cover (S2), the terminal budget (S3 (i)) and the leaf count at
-- the rate `2g²/A` (S3 (ii)) give the large event eventually in `M`.
example {K : ℝ} (hK : 1 < K) (p : unitInterval) (hp : 1 - (p : ℝ) = 1 / K)
    {κ A ε g : ℝ} (hA : 0 < A) (hε : 0 < ε) (hg : 0 < g)
    (hgap : (1 + ε) * Real.sqrt (dq (1 / K)) + g < κ) {cost r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hcover : ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * Real.sqrt M) (cost M))
    (hbudget : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * Real.sqrt M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈Real.sqrt M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧
          (P.fixed.card : ℝ) ≤ r M * Real.sqrt M)
    (hleaf : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * Real.sqrt M →
      Real.exp (cost M) *
        ((leavesT C (Thresholds.final ⌈Real.sqrt M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * Real.sqrt M) < 1 / ((M : ℝ) + 1)) :
    ∀ᶠ M in atTop, (deletionLaw (host M) p).real
      {ω | containsSidon (survivors M ω) ⌈κ * Real.sqrt M⌉₊} < 1 / ((M : ℝ) + 1) := by
  simpa only [seedSize_one_sub] using
    large_event_K hK p hp hA hε hg hgap hr hcover hbudget hleaf

-- The same for any retention `1 − p ∈ (0, 1)`.
example (p : unitInterval) (hb0 : 0 < 1 - (p : ℝ)) (hb1 : 1 - (p : ℝ) < 1)
    {κ A ε g : ℝ} (hA : 0 < A) (hε : 0 < ε) (hg : 0 < g)
    (hgap : (1 + ε) * Real.sqrt (dq (1 - (p : ℝ))) + g < κ) {cost r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hcover : ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * Real.sqrt M) (cost M))
    (hbudget : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * Real.sqrt M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈Real.sqrt M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧
          (P.fixed.card : ℝ) ≤ r M * Real.sqrt M)
    (hleaf : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * Real.sqrt M →
      Real.exp (cost M) *
        ((leavesT C (Thresholds.final ⌈Real.sqrt M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * Real.sqrt M) < 1 / ((M : ℝ) + 1)) :
    ∀ᶠ M in atTop, (deletionLaw (host M) p).real
      {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} < 1 / ((M : ℝ) + 1) :=
  large_event_eventually p hb0 hb1 hA hε hg hgap hr hcover hbudget hleaf

-- The hypotheses are met by the `41/50` row: `delta` has retention `1/64`, and
-- `κ = 1024/10⁴`, `ε = 10⁻⁸`, `g = 3/10⁴` satisfy the gap condition.
example : 1 - (delta : ℝ) = 1 / 64 := by norm_num [delta]

example : (1 + 1 / 10 ^ 8 : ℝ) * Real.sqrt (dq (1 / 64)) + 3 / 10000 < 1024 / 10000 := by
  have h : Real.sqrt (dq (1 / 64)) ≤ 10207 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [dq]⟩
  nlinarith only [h]

-- At cap `A = 24` and gap `g = 3/10⁴` the rate `2g²/A` is `LeafCount`'s `3/400000000`.
example : 2 * (3 / 10000 : ℝ) ^ 2 / 24 = 3 / 400000000 := by norm_num

/-- info: 'ErdosSwarm.Erdos530Marginal.LargeEventK.large_event_K' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_event_K

/-- info: 'ErdosSwarm.Erdos530Marginal.LargeEventK.large_event_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_event_eventually

/-- info: 'ErdosSwarm.Erdos530Marginal.LargeEventK.large_event_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_event_at

end ErdosSwarm.Erdos530Marginal.LargeEventK
