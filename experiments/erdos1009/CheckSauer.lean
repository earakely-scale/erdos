import ErdosSwarm

/-!
# Check: Erdős #1009, `erdos_1009.variants.sauer`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1009/CheckSauer.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1009.erdos_1009.variants.sauer :=
  ErdosSwarm.Results.erdos_1009_variants_sauer

example : type_of% @_root_.Erdos1009.erdos_1009.variants.sauer :=
  ErdosSwarm.Erdos1009.sauer_variant

-- The same statement, written out token for token as in FC 1009.lean:67-72.
section Literal

open Erdos1009

example : ∀ r : ℕ, 1 ≤ r → ∃ G : SimpleGraph (Fin (2 * r + 4)),
    G.edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 ∧
      ∀ T : Finset (Finset (Fin (2 * r + 4))), (∀ t ∈ T, G.IsNClique 3 t) →
        (T : Set (Finset (Fin (2 * r + 4)))).Pairwise (fun s t => (s ∩ t).card ≤ 1) →
          T.card ≤ 2 * (2 * r + 4) - 7 :=
  ErdosSwarm.Results.erdos_1009_variants_sauer

end Literal

section Graph

open ErdosSwarm.Erdos1009

-- Adjacency: distinct, and not both outside `{v < 4}` on the same side of `r + 4`.
example (r : ℕ) (u v : Fin (2 * r + 4)) : (sauer r).Adj u v ↔
    u ≠ v ∧ ¬ (4 ≤ u.val ∧ 4 ≤ v.val ∧ (u.val < r + 4 ↔ v.val < r + 4)) := Iff.rfl

-- `r = 2`, `n = 8`: parts `{0,1,2,3}`, `{4,5}`, `{6,7}`.
example : (sauer 2).Adj 0 1 := by decide
example : (sauer 2).Adj 4 6 := by decide
example : ¬ (sauer 2).Adj 4 5 := by decide
example : ¬ (sauer 2).Adj 6 7 := by decide
example : (sauer 2).degree 0 = 7 := by decide
example : (sauer 2).degree 5 = 6 := by decide
example : (sauer 2).IsNClique 3 {0, 4, 6} := by decide
example : (sauer 2).IsNClique 3 {0, 1, 4} := by decide
example : ¬ (sauer 2).IsNClique 3 {4, 6, 7} := by decide

-- The edge count in general and at `r = 2`: `4 · 7 + 4 · 6 = 2 · 26`.
example (r : ℕ) : (sauer r).edgeFinset.card = r ^ 2 + 8 * r + 6 := card_edgeFinset r
example : (sauer 2).edgeFinset.card = 26 := card_edgeFinset 2
example : (sauer 2).edgeSet.ncard = 8 ^ 2 / 4 + 2 * 8 - 6 := edgeSet_ncard 2

-- The triangle bound in general and at `r = 2` (at most `9`).
example (r : ℕ) (T : Finset (Finset (Fin (2 * r + 4)))) (hT : ∀ t ∈ T, (sauer r).IsNClique 3 t)
    (hP : (T : Set (Finset (Fin (2 * r + 4)))).Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    T.card ≤ 2 * (2 * r + 4) - 7 := card_le r T hT hP
example (T : Finset (Finset (Fin 8))) (hT : ∀ t ∈ T, (sauer 2).IsNClique 3 t)
    (hP : (T : Set (Finset (Fin 8))).Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    T.card ≤ 9 := card_le 2 T hT hP

end Graph

/--
info: 'ErdosSwarm.Results.erdos_1009_variants_sauer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1009_variants_sauer

/--
info: 'ErdosSwarm.Erdos1009.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1009.card_le

/--
info: 'ErdosSwarm.Erdos1009.edgeSet_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1009.edgeSet_ncard
