import ErdosSwarm

/-!
# Check: Erdős #1009, triangle packings of `Kₙ` (`ErdosSwarm.Erdos1009Packing`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1009/packing/CheckPacking.lean`

`three_mul_card_le`: a packing of edge-disjoint triangles in `Kₙ` has `3 |T| ≤ n ⌊(n-1)/2⌋`.
With FC's body as the hypothesis `hf` (FC 1009.lean:55-58 after `∃ f : ℕ,`, token for token),
`le_of_complete` applies it to `Kₙ`, `K₈` (`k = 12`) forces `f ≥ 4` for every `c > 3/2`, and
`K_{2m}` (`k = m(m-1)`) forces `f ≥ ⌊m(m-1)/3⌋` for every `c > (m-1)/2`.
-/

open ErdosSwarm.Erdos1009Packing

-- The `hf` used below is FC's body: `erdos_1009` (its statement only, taken by `type_of%`) is
-- `∀ c : ℝ, 0 < c → ∃ f : ℕ, hf`.
example : (type_of% @_root_.Erdos1009.erdos_1009) =
    ∀ c : ℝ, 0 < c → ∃ f : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f :=
  rfl

-- A packing of edge-disjoint triangles in `Kₙ` has `3 |T| ≤ n ⌊(n-1)/2⌋`.
example (n : ℕ) (T : Finset (Finset (Fin n)))
    (hT : (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (h3 : ∀ t ∈ T, t.card = 3) : 3 * T.card ≤ n * ((n - 1) / 2) :=
  three_mul_card_le n T hT h3

-- FC's body applied to `Kₙ`.
example (c : ℝ) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f)
    (n k : ℕ) (hk : n ^ 2 / 4 + k ≤ n.choose 2) (hc : (k : ℝ) < c * n) :
    k ≤ n * ((n - 1) / 2) / 3 + f :=
  le_of_complete c f hf n k hk hc

-- `c > 3/2` forces `f ≥ 4` (`K₈`).
example (c : ℝ) (hc : 3 / 2 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    4 ≤ f :=
  four_le_of_three_halves_lt c hc f hf

-- `c > (m-1)/2` forces `f ≥ ⌊m(m-1)/3⌋` (`K_{2m}`).
example (c : ℝ) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f)
    (m : ℕ) (hc : ((m : ℝ) - 1) / 2 < c) : m * (m - 1) / 3 ≤ f :=
  mul_pred_div_three_le c f hf m hc

-- Instance: `m = 10` (`K₂₀`, `k = 90 < 20c`) gives `30 ≤ f` for every `c > 9/2`.
example (c : ℝ) (hc : 9 / 2 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    30 ≤ f :=
  mul_pred_div_three_le c f hf 10 (by norm_num; linarith)

-- The same instance from FC's statement itself.
example (h : type_of% @_root_.Erdos1009.erdos_1009) (c : ℝ) (hc : 9 / 2 < c) :
    ∃ f : ℕ, 30 ≤ f := by
  obtain ⟨f, hf⟩ := h c (by linarith)
  exact ⟨f, mul_pred_div_three_le c f hf 10 (by norm_num; linarith)⟩

/-- info: 'ErdosSwarm.Erdos1009Packing.mul_pred_div_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1009Packing.mul_pred_div_three_le

/-- info: 'ErdosSwarm.Erdos1009Packing.four_le_of_three_halves_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1009Packing.four_le_of_three_halves_lt
