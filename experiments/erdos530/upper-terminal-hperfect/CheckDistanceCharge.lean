import ErdosSwarm

/-!
Fixture for `ErdosSwarm.Erdos530Marginal.DistanceCharge`: one exceptional set of ordered pairs, outside
which opposite pairs with the same label are popular edges. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

open Finset ErdosSwarm.Erdos530Marginal ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical

-- the statement at full generality
example {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ : ℕ) :
    ∃ B : Finset (ℕ × ℕ), #B ≤ 4 * #(adjPairs P.graph P.live) * (140 * L ^ 2 + θ) ∧
      (∀ x y, (x, y) ∈ B → (y, x) ∈ B) ∧
      ∀ x ∈ P.live, ∀ y ∈ P.live, (x, y) ∉ B → ∀ u ∈ P.live, ∀ v ∈ P.live, y ≠ v →
        P.graph.Adj x u → ∀ b, pairLabel b (x, u) = pairLabel b (y, v) →
          u ∈ popularNbrs P.graph P.live θ x ∧ v ∈ popularNbrs P.graph P.live θ y :=
  exists_distance_charge hL hP θ

-- both labels written out, equal signed differences or equal sums, and the second pair is an edge
example {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ : ℕ) :
    ∃ B : Finset (ℕ × ℕ), #B ≤ 4 * #(adjPairs P.graph P.live) * (140 * L ^ 2 + θ) ∧
      ∀ x ∈ P.live, ∀ y ∈ P.live, (x, y) ∉ B → ∀ u ∈ P.live, ∀ v ∈ P.live, y ≠ v →
        P.graph.Adj x u → (u : ℤ) - x = v - y ∨ (x : ℤ) + u = y + v →
          P.graph.Adj y v ∧ Popular P.graph P.live θ x u ∧ Popular P.graph P.live θ y v := by
  obtain ⟨B, hB, -, h⟩ := exists_distance_charge hL hP θ
  refine ⟨B, hB, fun x hx y hy hn u hu v hv hne ha hl => ?_⟩
  have key : ∃ b, pairLabel b (x, u) = pairLabel b (y, v) := by
    rcases hl with hl | hl
    · exact ⟨true, by simpa [pairLabel] using hl⟩
    · exact ⟨false, by simpa [pairLabel] using hl⟩
  obtain ⟨b, hb⟩ := key
  obtain ⟨h1, h2⟩ := h x hx y hy hn u hu v hv hne ha b hb
  exact ⟨(mem_filter.mp h2).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩

#print axioms exists_distance_charge
