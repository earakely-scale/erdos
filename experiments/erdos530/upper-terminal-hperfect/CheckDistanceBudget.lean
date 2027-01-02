import ErdosSwarm

/-!
Fixture for `ErdosSwarm.Erdos530Marginal.DistanceBudget`: the cost and the uniform budget of t-b90d515265, §4,
restated with the cost, `m = √M`, `L` and `θ` written out. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

open Finset Filter ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

/-- The doubled sum: each discarded unordered configuration is charged in both orders. -/
example (P : Leaf) (L θ : ℕ) : distanceCost P L θ =
    2 * (4 * #(adjPairs P.graph P.live) * (140 * L ^ 2 + θ) + #(popularBad P.graph P.live θ) * #P.live +
      #(adjPairs P.graph P.live) + progCount P.live + 16 * #(edgeFreeQuadruples P.graph P.live)) := by
  simp only [distanceCost]
  ring

/-- The budget, uniform in the container and its leaves. -/
example {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C : Finset ℕ, (#C : ℝ) ≤ A * Real.sqrt M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈Real.sqrt M ^ (1 / 8 : ℝ)⌉₊),
        let L := ⌈Real.sqrt M ^ (1 / 8 : ℝ)⌉₊
        let θ := ⌈Real.sqrt (Real.sqrt M ^ (1 / 8 : ℝ)) ^ 13⌉₊
        let n : ℝ := #P.live
        let e : ℝ := #(adjPairs P.graph P.live)
        let X : ℝ := #(popularBad P.graph P.live θ)
        let P₃ : ℝ := progCount P.live
        let Q : ℝ := #(edgeFreeQuadruples P.graph P.live)
        (n + 2 * (4 * e * (140 * L ^ 2 + θ) + X * n + e + P₃ + 16 * Q)) / M < ε ^ 2 := by
  filter_upwards [distance_budget_eventually hA hε] with M h C hC P hP
  have := h hC P hP
  simp only [distanceCost, m, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at this
  intro L θ n e X P₃ Q
  rw [mul_comm 16 Q]
  exact this

#print axioms distance_budget_eventually
