import ErdosSwarm.Erdos1009Sauer

/-!
# Erdős Problem 1009: both ends at small `n`

FC's `Erdos1009.erdos_1009` asks for `f(c)` such that, for every `n`, every graph on `n` vertices
with at least `⌊n²/4⌋ + k` edges and `k < c n` has at least `k - f(c)` edge-disjoint triangles.

* `k_le_one`: for `k ≤ 1` no slack is needed. For `k = 1` the graph has more than `⌊n²/4⌋` edges,
  so by Mantel's theorem (Mathlib's `CliqueFree.card_edgeFinset_le` with `r = 2`) it has a
  triangle.
* `packing_K5_le_two`: three 3-subsets of `Fin 5` always contain two that share two vertices
  (checked by `decide`), so a family of edge-disjoint triangles in `K₅` has at most 2 members.
  Likewise two distinct 3-subsets of `Fin 4` share two vertices, so `K₄` has at most one.
* `one_le_of_half_lt`: `K₄` has `6 = ⌊16/4⌋ + 2` edges and `2 < 4c` when `c > 1/2`, but only one
  edge-disjoint triangle, so FC's body forces `f ≥ 1`. Erdős's threshold `c < 1/2` for `f = 0`
  is sharp in FC's all-`n` wording.
* `two_le_of_four_fifths_lt`: `K₅` has `10 = ⌊25/4⌋ + 4` edges and `4 < 5c` when `c > 4/5`, but
  only two edge-disjoint triangles, so FC's body forces `f ≥ 2`.
-/

namespace ErdosSwarm.Erdos1009

open Finset SimpleGraph

/-- Mantel: a triangle-free graph on `Fin n` has at most `⌊n²/4⌋` edges. -/
theorem card_edgeFinset_le_of_cliqueFree_three {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) : #G.edgeFinset ≤ n ^ 2 / 4 := by
  have h := hG.card_edgeFinset_le (r := 2)
  simp only [Fintype.card_fin] at h
  have hc : (n % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt n (by norm_num))
  rw [hc, add_zero, show (2 : ℕ) - 1 = 1 from rfl, mul_one, show (2 : ℕ) * 2 = 4 from rfl] at h
  exact h.trans (Nat.div_le_div_right (Nat.sub_le _ _))

/-- With `k ≤ 1` extra edges over `⌊n²/4⌋`, there are `k` edge-disjoint triangles (`f = 0`). -/
theorem k_le_one (n k : ℕ) (G : SimpleGraph (Fin n)) (hk : k ≤ 1)
    (hG : n ^ 2 / 4 + k ≤ G.edgeSet.ncard) :
    ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
      (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨∅, by simp, by simp, le_rfl⟩
  · have hnot : ¬ G.CliqueFree 3 := by
      intro hcf
      have h := card_edgeFinset_le_of_cliqueFree_three G hcf
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hG
      omega
    obtain ⟨t, ht⟩ : ∃ t, G.IsNClique 3 t := by
      by_contra h
      exact hnot fun t ht => h ⟨t, ht⟩
    refine ⟨{t}, by simpa using ht, by simp, by simp⟩

/-- Three 3-subsets of `Fin 5` with pairwise intersections of size at most 1 do not exist. -/
theorem no_three_K5 : ∀ a ∈ powersetCard 3 (univ : Finset (Fin 5)),
    ∀ b ∈ powersetCard 3 (univ : Finset (Fin 5)), ∀ c ∈ powersetCard 3 (univ : Finset (Fin 5)),
      a ≠ b → a ≠ c → b ≠ c → (a ∩ b).card ≤ 1 → (a ∩ c).card ≤ 1 → (b ∩ c).card ≤ 1 → False := by
  decide +kernel

/-- Two distinct 3-subsets of `Fin 4` share at least two elements. -/
theorem two_le_inter_K4 : ∀ a ∈ powersetCard 3 (univ : Finset (Fin 4)),
    ∀ b ∈ powersetCard 3 (univ : Finset (Fin 4)), a ≠ b → 2 ≤ (a ∩ b).card := by
  decide +kernel

/-- A family of edge-disjoint triangles in `K₅` has at most two members. -/
theorem packing_K5_le_two (T : Finset (Finset (Fin 5)))
    (hT : (T : Set (Finset (Fin 5))).Pairwise (fun s t => (s ∩ t).card ≤ 1)) (h3 : ∀ t ∈ T, t.card = 3) :
    T.card ≤ 2 := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
  have hm : ∀ t ∈ T, t ∈ powersetCard 3 (univ : Finset (Fin 5)) := fun t ht =>
    mem_powersetCard.mpr ⟨subset_univ _, h3 t ht⟩
  exact no_three_K5 a (hm a ha) b (hm b hb) c (hm c hc) hab hac hbc (hT ha hb hab)
    (hT ha hc hac) (hT hb hc hbc)

/-- A family of edge-disjoint triangles in `K₄` has at most one member. -/
theorem packing_K4_le_one (T : Finset (Finset (Fin 4)))
    (hT : (T : Set (Finset (Fin 4))).Pairwise (fun s t => (s ∩ t).card ≤ 1)) (h3 : ∀ t ∈ T, t.card = 3) :
    T.card ≤ 1 := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  have hm : ∀ t ∈ T, t ∈ powersetCard 3 (univ : Finset (Fin 4)) := fun t ht =>
    mem_powersetCard.mpr ⟨subset_univ _, h3 t ht⟩
  have h1 := hT ha hb hab
  have h2 := two_le_inter_K4 a (hm a ha) b (hm b hb) hab
  simp only at h1
  omega

/-- The complete graph on `Fin m` has `m choose 2` edges. -/
theorem ncard_edgeSet_top (m : ℕ) : (⊤ : SimpleGraph (Fin m)).edgeSet.ncard = m.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- In FC's all-`n` statement, `c > 1/2` forces `f ≥ 1` (witness `K₄`, `k = 2`). -/
theorem one_le_of_half_lt (c : ℝ) (hc : 1 / 2 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    1 ≤ f := by
  have hE : 4 ^ 2 / 4 + 2 ≤ (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard := by
    rw [ncard_edgeSet_top]; decide
  have hk : ((2 : ℕ) : ℝ) < c * (4 : ℕ) := by push_cast; linarith
  obtain ⟨T, hT3, hTp, hTk⟩ := hf 4 2 ⊤ hE hk
  have := packing_K4_le_one T hTp (fun t ht => (hT3 t ht).card_eq)
  omega

/-- In FC's all-`n` statement, `c > 4/5` forces `f ≥ 2` (witness `K₅`, `k = 4`). -/
theorem two_le_of_four_fifths_lt (c : ℝ) (hc : 4 / 5 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    2 ≤ f := by
  have hE : 5 ^ 2 / 4 + 4 ≤ (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard := by
    rw [ncard_edgeSet_top]; decide
  have hk : ((4 : ℕ) : ℝ) < c * (5 : ℕ) := by push_cast; linarith
  obtain ⟨T, hT3, hTp, hTk⟩ := hf 5 4 ⊤ hE hk
  have := packing_K5_le_two T hTp (fun t ht => (hT3 t ht).card_eq)
  omega

end ErdosSwarm.Erdos1009
