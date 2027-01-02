import ErdosSwarm

/-!
Fixture for `ErdosSwarm.Erdos530Marginal.DistanceCover`: one discarded set of ordered pairs, and for
every positive distance a matching covered by two cliques. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

open Finset ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open scoped Classical

-- the statement at full generality, with `progCount` written out
example (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) (B : Finset (ℕ × ℕ))
    (hs : ∀ x y, (x, y) ∈ B → (y, x) ∈ B)
    (hc : ∀ x ∈ U, ∀ y ∈ U, (x, y) ∉ B → ∀ u ∈ U, ∀ v ∈ U, y ≠ v → G.Adj x u →
      ∀ b, pairLabel b (x, u) = pairLabel b (y, v) →
        u ∈ popularNbrs G U θ x ∧ v ∈ popularNbrs G U θ y) :
    ∃ D : Finset (ℕ × ℕ),
      #D ≤ 2 * (#B + #(popularBad G U θ) * #U + #(adjPairs G U) +
        #((U ×ˢ U ×ˢ U).filter fun t => t.1 + t.2.1 = 2 * t.2.2) +
          #(edgeFreeQuadruples G U) * 16) ∧
      (∀ x y, (x, y) ∈ D → (y, x) ∈ D) ∧
      ∀ d : ℕ, 0 < d → ∃ K ⊆ U, ∃ J ⊆ U, G.IsClique (K : Set ℕ) ∧ G.IsClique (J : Set ℕ) ∧
        ∀ x ∈ U, ∀ y ∈ U, Nat.dist x y = d → (x, y) ∉ D →
          x ∈ K ∪ J ∧ ∀ z ∈ U, Nat.dist x z = d → y = z :=
  exists_distance_cover hs hc

-- the hypothesis on `B` with the labels written out: equal signed differences, or equal sums
example (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) (B : Finset (ℕ × ℕ))
    (hs : ∀ x y, (x, y) ∈ B → (y, x) ∈ B)
    (hc : ∀ x ∈ U, ∀ y ∈ U, (x, y) ∉ B → ∀ u ∈ U, ∀ v ∈ U, y ≠ v → G.Adj x u →
      (u : ℤ) - x = v - y ∨ (x : ℤ) + u = y + v →
        u ∈ popularNbrs G U θ x ∧ v ∈ popularNbrs G U θ y) :
    ∃ D : Finset (ℕ × ℕ), (∀ x y, (x, y) ∈ D → (y, x) ∈ D) ∧
      ∀ d : ℕ, 0 < d → ∃ K ⊆ U, ∃ J ⊆ U, G.IsClique (K : Set ℕ) ∧ G.IsClique (J : Set ℕ) ∧
        ∀ x ∈ U, ∀ y ∈ U, Nat.dist x y = d → (x, y) ∉ D → x ∈ K ∪ J ∧ y ∈ K ∪ J := by
  obtain ⟨D, -, hD, h⟩ := exists_distance_cover (G := G) (U := U) (θ := θ) hs
    fun x hx y hy hn u hu v hv hne ha b hl => hc x hx y hy hn u hu v hv hne ha (by
      cases b
      · exact .inr (by simpa [pairLabel] using hl)
      · exact .inl (by simpa [pairLabel] using hl))
  refine ⟨D, hD, fun d hd => ?_⟩
  obtain ⟨K, hK, J, hJ, cK, cJ, hKJ⟩ := h d hd
  exact ⟨K, hK, J, hJ, cK, cJ, fun x hx y hy he hn => ⟨(hKJ x hx y hy he hn).1,
    (hKJ y hy x hx ((Nat.dist_comm y x).trans he) fun m => hn (hD _ _ m)).1⟩⟩

-- the hypotheses can be met with nothing in `B`: no edges at all
example (U : Finset ℕ) (θ : ℕ) : ∃ D : Finset (ℕ × ℕ),
    #D ≤ 2 * (#(∅ : Finset (ℕ × ℕ)) + #(popularBad ⊥ U θ) * #U + #(adjPairs ⊥ U) +
      ErdosSwarm.Erdos530Gap96.progCount U + #(edgeFreeQuadruples ⊥ U) * 16) :=
  (exists_distance_cover (B := ∅) (by simp) (by simp)).imp fun _ h => h.1

#print axioms exists_distance_cover
