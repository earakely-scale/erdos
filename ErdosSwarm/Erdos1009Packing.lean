import FormalConjectures.ErdosProblems.«1009»

/-!
# Erdős Problem 1009: triangle packings of `Kₙ` force `f ≥ (4/3 + o(1)) c²`

FC's `Erdos1009.erdos_1009` asks for `f(c)` such that, for every `n`, every graph on `n` vertices
with at least `⌊n²/4⌋ + k` edges and `k < c n` has at least `k - f(c)` edge-disjoint triangles.
In this all-`n` wording, complete graphs alone force `f(c)` to grow quadratically in `c`, because
they have few edge-disjoint triangles compared with their `k`.

* `three_mul_card_le`: a family `T` of 3-subsets of `Fin n` that pairwise share at most one
  element has `3 |T| ≤ n ⌊(n-1)/2⌋`. For a vertex `v`, the sets `t.erase v` with `v ∈ t ∈ T` are
  pairwise disjoint 2-subsets of `univ.erase v`, so at most `⌊(n-1)/2⌋` members of `T` contain
  `v` (`card_biUnion`). Summing over `v` (Mathlib's double count `Finset.sum_card_le`) gives
  the bound.
* `le_of_complete`: applying FC's body to `⊤ : SimpleGraph (Fin n)` (with `⌊n²/4⌋ + k ≤ C(n,2)`
  and `k < c n`) gives `k ≤ ⌊n ⌊(n-1)/2⌋ / 3⌋ + f`.
* `four_le_of_three_halves_lt`: `K₈` has `28 = 16 + 12` edges and packs at most
  `8 · 3 / 3 = 8` triangles, so `c > 3/2` forces `f ≥ 4`. (Győri's even-`n` threshold for
  `f = 0` is `c < 3/2`.)
* `mul_pred_div_three_le`: `K_{2m}` has `m² + m(m-1)` edges and packs at most
  `2m(m-1)/3` triangles, so `c > (m-1)/2` forces `f ≥ ⌊m(m-1)/3⌋`. As `m ≈ 2c`, this is
  `f(c) ≥ (4/3 + o(1)) c²`.

The hypothesis `hf` in each statement is FC 1009.lean's body after `∃ f : ℕ,`, token for token
(as in `ErdosSwarm.Erdos1009Complete`). `erdos_1009` itself is not proved here.
-/

namespace ErdosSwarm.Erdos1009Packing

open Finset SimpleGraph

/-- At most `⌊(n-1)/2⌋` members of a family of 3-subsets of `Fin n` that pairwise share at most
one element contain a given vertex `v`. -/
theorem card_filter_mem_le (n : ℕ) (T : Finset (Finset (Fin n)))
    (hT : (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (h3 : ∀ t ∈ T, t.card = 3) (v : Fin n) :
    #{t ∈ T | v ∈ t} ≤ (n - 1) / 2 := by
  set S := {t ∈ T | v ∈ t} with hS
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun t => t.erase v) := by
    intro s hs t ht hst
    simp only [hS, mem_coe, mem_filter] at hs ht
    refine Finset.disjoint_left.mpr fun a has hat => ?_
    have h1 := hT hs.1 ht.1 hst
    have hsub : ({a, v} : Finset (Fin n)) ⊆ s ∩ t := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨mem_of_mem_erase has, mem_of_mem_erase hat⟩
      · exact mem_inter.mpr ⟨hs.2, ht.2⟩
    have h2 : ({a, v} : Finset (Fin n)).card = 2 := card_pair (ne_of_mem_erase has)
    have := card_le_card hsub
    simp only at h1
    omega
  have hcard : #(S.biUnion fun t => t.erase v) = 2 * #S := by
    rw [card_biUnion hdisj, mul_comm]
    refine sum_const_nat fun t ht => ?_
    simp only [hS, mem_filter] at ht
    rw [card_erase_of_mem ht.2, h3 t ht.1]
  have hsub : (S.biUnion fun t => t.erase v) ⊆ univ.erase v := by
    intro x hx
    simp only [mem_biUnion] at hx
    obtain ⟨t, -, hx⟩ := hx
    exact mem_erase.mpr ⟨ne_of_mem_erase hx, mem_univ x⟩
  have hle := card_le_card hsub
  rw [hcard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle
  omega

/-- A family of 3-subsets of `Fin n` that pairwise share at most one element (a packing of
edge-disjoint triangles in `Kₙ`) has `3 |T| ≤ n ⌊(n-1)/2⌋`. -/
theorem three_mul_card_le (n : ℕ) (T : Finset (Finset (Fin n)))
    (hT : (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (h3 : ∀ t ∈ T, t.card = 3) : 3 * T.card ≤ n * ((n - 1) / 2) := by
  have h := Finset.sum_card_le (B := T) (n := (n - 1) / 2) (card_filter_mem_le n T hT h3)
  rw [Fintype.card_fin, sum_congr rfl h3, sum_const_nat (fun _ _ => rfl), mul_comm] at h
  · exact h

/-- The complete graph on `Fin n` has `n choose 2` edges. -/
theorem ncard_edgeSet_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- FC's body applied to `Kₙ`: if `⌊n²/4⌋ + k ≤ C(n,2)` and `k < c n`, then
`k ≤ ⌊n ⌊(n-1)/2⌋ / 3⌋ + f`. -/
theorem le_of_complete (c : ℝ) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f)
    (n k : ℕ) (hk : n ^ 2 / 4 + k ≤ n.choose 2) (hc : (k : ℝ) < c * n) :
    k ≤ n * ((n - 1) / 2) / 3 + f := by
  obtain ⟨T, hT3, hTp, hTk⟩ := hf n k ⊤ (by rw [ncard_edgeSet_top]; exact hk) hc
  have h := three_mul_card_le n T hTp (fun t ht => (hT3 t ht).card_eq)
  generalize n * ((n - 1) / 2) = M at h ⊢
  omega

/-- In FC's all-`n` statement, `c > 3/2` forces `f ≥ 4` (witness `K₈`, `k = 12`). -/
theorem four_le_of_three_halves_lt (c : ℝ) (hc : 3 / 2 < c) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f) :
    4 ≤ f := by
  have h := le_of_complete c f hf 8 12 (by decide) (by push_cast; linarith)
  norm_num at h
  omega

/-- In FC's all-`n` statement, `c > (m-1)/2` forces `f ≥ ⌊m(m-1)/3⌋` (witness `K_{2m}`,
`k = m(m-1)`). So `f(c) ≥ (4/3 + o(1)) c²`. -/
theorem mul_pred_div_three_le (c : ℝ) (f : ℕ)
    (hf : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
        ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
          (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f)
    (m : ℕ) (hc : ((m : ℝ) - 1) / 2 < c) : m * (m - 1) / 3 ≤ f := by
  rcases m with _ | j
  · simp
  simp only [Nat.add_sub_cancel] at hc ⊢
  push_cast at hc
  have hk : (2 * (j + 1)) ^ 2 / 4 + (j + 1) * j ≤ (2 * (j + 1)).choose 2 := by
    rw [Nat.choose_two_right, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
      show (2 * (j + 1)) ^ 2 = 4 * (j + 1) ^ 2 by ring,
      show 2 * (j + 1) * (2 * j + 1) = 2 * ((j + 1) * (2 * j + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  have hcr : (((j + 1) * j : ℕ) : ℝ) < c * ((2 * (j + 1) : ℕ) : ℝ) := by
    push_cast
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have h := le_of_complete c f hf (2 * (j + 1)) ((j + 1) * j) hk hcr
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
    show 2 * (j + 1) * j = 2 * ((j + 1) * j) by ring] at h
  generalize (j + 1) * j = x at h ⊢
  omega

end ErdosSwarm.Erdos1009Packing
