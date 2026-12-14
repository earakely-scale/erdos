import ErdosSwarm

/-!
# Check: Erdős #1009, both ends at small `n` (`ErdosSwarm.Erdos1009Complete`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1009/complete/CheckComplete.lean`

`k_le_one`: Mantel gives `f = 0` for `k ≤ 1`. `packing_K5_le_two`: `K₅` holds at most two
edge-disjoint triangles. With FC's body as a hypothesis, `K₄` (`k = 2`) forces `f ≥ 1` for every
`c > 1/2`, and `K₅` (`k = 4`) forces `f ≥ 2` for every `c > 4/5`.
-/

open ErdosSwarm.Erdos1009

-- `k ≤ 1`: no slack is needed.
example (n k : ℕ) (G : SimpleGraph (Fin n)) (hk : k ≤ 1)
    (hG : n ^ 2 / 4 + k ≤ G.edgeSet.ncard) :
    ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
      (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card :=
  k_le_one n k G hk hG

-- `K₅` packs at most two edge-disjoint triangles.
example (T : Finset (Finset (Fin 5)))
    (hT : (T : Set (Finset (Fin 5))).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (h3 : ∀ t ∈ T, t.card = 3) : T.card ≤ 2 :=
  packing_K5_le_two T hT h3

-- `c > 1/2` forces `f ≥ 1`; the hypothesis is FC 1009.lean:55-58's body token for token.
example (c : ℝ) (hc : 1 / 2 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    1 ≤ f :=
  one_le_of_half_lt c hc f hf

-- `c > 4/5` forces `f ≥ 2`.
example (c : ℝ) (hc : 4 / 5 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    2 ≤ f :=
  two_le_of_four_fifths_lt c hc f hf

-- The `hf` hypothesis is FC's body itself: both theorems apply to the `f` that FC's
-- `erdos_1009` (taken by `type_of%`, so no `sorry`) would give.
example (h : type_of% @_root_.Erdos1009.erdos_1009) (c : ℝ) (hc : 4 / 5 < c) :
    ∃ f : ℕ, 2 ≤ f := by
  obtain ⟨f, hf⟩ := h c (by linarith)
  exact ⟨f, two_le_of_four_fifths_lt c hc f hf⟩

example (h : type_of% @_root_.Erdos1009.erdos_1009) (c : ℝ) (hc : 1 / 2 < c) :
    ∃ f : ℕ, 1 ≤ f := by
  obtain ⟨f, hf⟩ := h c (by linarith)
  exact ⟨f, one_le_of_half_lt c hc f hf⟩

-- The witnesses: `⊤` has `6 = 16/4 + 2` edges on `Fin 4` and `10 = 25/4 + 4` on `Fin 5`.
example : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := ncard_edgeSet_top 4
example : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10 := ncard_edgeSet_top 5
example : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
example : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
example : 4 ^ 2 / 4 + 2 = 6 ∧ 5 ^ 2 / 4 + 4 = 10 := by decide

-- Two edge-disjoint triangles in `K₅` exist, so the bound 2 is attained.
example : ((({0, 1, 2} : Finset (Fin 5)) ∩ {0, 3, 4}).card ≤ 1) ∧
    (⊤ : SimpleGraph (Fin 5)).IsNClique 3 {0, 1, 2} ∧
    (⊤ : SimpleGraph (Fin 5)).IsNClique 3 {0, 3, 4} := by decide

/--
info: 'ErdosSwarm.Erdos1009.one_le_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms one_le_of_half_lt

/--
info: 'ErdosSwarm.Erdos1009.two_le_of_four_fifths_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_le_of_four_fifths_lt
