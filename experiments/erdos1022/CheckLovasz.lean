import ErdosSwarm

/-!
Fixture for Erdős #1022, `variants.lovasz`: `IsGreatest {c | SparseImpliesPropertyB 2 c} 1`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Finset ErdosSwarm.Erdos1022Lovasz

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1022.erdos_1022.variants.lovasz :=
  ErdosSwarm.Results.erdos_1022_variants_lovasz

namespace Erdos1022

-- the FC statement, token for token (FC 1022.lean, inside `namespace Erdos1022`)
example :
    IsGreatest {c : ℝ | SparseImpliesPropertyB 2 c} 1 :=
  ErdosSwarm.Results.erdos_1022_variants_lovasz

end Erdos1022

-- `c = 1` works, and every `c > 1` fails (here `c = 3/2`)
example : Erdos1022.SparseImpliesPropertyB 2 1 := sparseImpliesPropertyB_two_one
example : ¬ Erdos1022.SparseImpliesPropertyB 2 (3 / 2) := fun h => by
  have := le_one_of_sparseImpliesPropertyB h
  norm_num at this

-- every `c ≤ 1` also works (the condition only gets stronger)
example (c : ℝ) (hc : c ≤ 1) : Erdos1022.SparseImpliesPropertyB 2 c := fun F hF hX =>
  sparseImpliesPropertyB_two_one F hF fun X hXne =>
    (hX X hXne).trans_le (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

-- the triangle: three edges of size 2, no property B, and at most `|X|` edges inside any `X`
example : triangle = {{0, 1}, {1, 2}, {0, 2}} := rfl
example : #triangle = 3 := by decide
example : ¬ triangle.HasPropertyB := not_hasPropertyB_triangle
example : #(triangle.filter (· ⊆ {0, 1, 2})) = 3 := by decide
example : (triangle.hypergraphInduce {0, 1, 2}).card = 3 := by decide
example : #(triangle.filter (· ⊆ {0, 1})) = 1 := by decide
example : ¬ Sparse triangle := fun h => by
  have := h {0, 1, 2} (by decide)
  revert this; decide

-- a sparse family with a member of size 3: the path `{0,1,2}, {2,3}` has property B
theorem path_sparse : Sparse ({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)) := by
  intro X _
  have h := card_le_card (filter_subset (· ⊆ X) ({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)))
  by_cases h3 : ({2, 3} : Finset ℕ) ⊆ X
  · by_cases h012 : ({0, 1, 2} : Finset ℕ) ⊆ X
    · have : ({0, 1, 2, 3} : Finset ℕ) ⊆ X := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact h012 (by decide)
        · exact h012 (by decide)
        · exact h012 (by decide)
        · exact h3 (by decide)
      have := card_le_card this
      have h2 : #({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)) = 2 := by decide
      simp only [h2] at h
      have h4 : #({0, 1, 2, 3} : Finset ℕ) = 4 := by decide
      omega
    · have hle : #(({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)).filter (· ⊆ X)) ≤ 1 := by
        rw [filter_insert, if_neg h012, filter_singleton, if_pos h3]; simp
      have := card_le_card h3
      have h2 : #({2, 3} : Finset ℕ) = 2 := by decide
      omega
  · have hle : #(({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)).filter (· ⊆ X)) ≤ 1 := by
      rw [filter_insert, filter_singleton, if_neg h3]; split_ifs <;> simp
    by_cases h0 : #(({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)).filter (· ⊆ X)) = 0
    · rw [h0]; exact card_pos.2 ‹_›
    · have hX : ({0, 1, 2} : Finset ℕ) ⊆ X := by
        by_contra hn
        rw [filter_insert, filter_singleton, if_neg h3, if_neg hn] at h0; simp at h0
      have := card_le_card hX
      have h3' : #({0, 1, 2} : Finset ℕ) = 3 := by decide
      omega
-- the same family satisfies FC's hypotheses with `t = 2`, `c = 1` ...
theorem path_two_le : ∀ A ∈ ({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)), 2 ≤ #A := by decide
theorem path_sparse_fc : ∀ X : Finset ℕ, X.Nonempty →
    ((({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)).hypergraphInduce X).card : ℝ) <
      1 * (X.card : ℝ) := fun X hX => by
  rw [one_mul]
  exact_mod_cast path_sparse X hX
-- ... so the exported theorem (its `1 ∈ S` half) gives property B
example : ({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)).HasPropertyB :=
  ErdosSwarm.Results.erdos_1022_variants_lovasz.1 _ path_two_le path_sparse_fc
example : ({{0, 1, 2}, {2, 3}} : Finset (Finset ℕ)).HasPropertyB :=
  hasPropertyB_of_sparse _ _ le_rfl path_two_le path_sparse

/-- info: 'ErdosSwarm.Results.erdos_1022_variants_lovasz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1022_variants_lovasz
