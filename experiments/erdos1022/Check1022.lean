import ErdosSwarm

/-!
Fixture for Erdős #1022: `erdos_1022` (no `c_t → ∞` makes sparse families have property B) and
`variants.lt_two` (`c_t < 2` for every `t`), via a 2-degenerate family with no property B.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Finset ErdosSwarm.Erdos1022

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos1022.erdos_1022.variants.lt_two :=
  ErdosSwarm.Results.erdos_1022_variants_lt_two

example : type_of% @_root_.Erdos1022.erdos_1022 :=
  ErdosSwarm.Results.erdos_1022

namespace Erdos1022

-- the FC statements, token for token (FC 1022.lean, inside `namespace Erdos1022`)
example :
    ¬ ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
      ∀ t : ℕ, SparseImpliesPropertyB t (c t) :=
  ErdosSwarm.Results.erdos_1022

example :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 :=
  ErdosSwarm.Results.erdos_1022_variants_lt_two

end Erdos1022

-- `s = 0`: base `{0}`, one gadget vertex `g`; edges `{0, g}` and `{g}`
example : #(family 0) = 2 := by decide
-- `s = 1`: three 2-subsets of `Fin 3`, two gadget vertices each: `3·2 + 3 = 9` edges
example : #(family 1) = 9 := by decide
-- the type `V 1 = Fin 3 ⊕ (Finset (Fin 3) × Fin 2)` has `3 + 8·2 = 19` elements: it has gadget
-- slots for all 8 subsets of `Fin 3`, but only the 3 base vertices and the `3·2` gadget vertices
-- of the 2-subsets lie on edges, so the hypergraph itself has 9 vertices
example : #(Finset.univ : Finset (V 1)) = 19 := by decide
example : #((family 1).biUnion id) = 9 := by decide
-- the 9 used vertices contain all 9 edges, `9 < 2·9`
example : #((family 1).filter (· ⊆ (family 1).biUnion id)) = 9 := by decide
example : #((family 1).filter (· ⊆ (family 1).biUnion id)) <
    2 * #((family 1).biUnion id) := by decide
-- the whole vertex set of `V 1` (19 vertices) contains all 9 edges, `9 < 2·19`
example : #((family 1).filter (· ⊆ Finset.univ)) = 9 := by decide
example : #((family 1).filter (· ⊆ Finset.univ)) = 0 ∨
    #((family 1).filter (· ⊆ Finset.univ)) < 2 * #(Finset.univ : Finset (V 1)) :=
  card_filter_subset 1 Finset.univ
-- edges of the `s = 2` family have at least 3 vertices, and no 2-colouring is proper
example (A : Finset (V 2)) (hA : A ∈ family 2) : 3 ≤ #A := le_card_of_mem_family 2 hA
example : ¬ (family 1).HasPropertyB := not_hasPropertyB 1
example : ¬ (family 2).HasPropertyB := not_hasPropertyB 2

-- the threshold `2` is never sparse enough, for any `t`
example : ¬ Erdos1022.SparseImpliesPropertyB 0 2 := fun h => lt_irrefl _ (lt_two 0 2 h)
example (t : ℕ) (c : ℝ) (hc : 2 ≤ c) : ¬ Erdos1022.SparseImpliesPropertyB t c :=
  fun h => absurd (lt_two t c h) (not_lt.2 hc)

/--
info: 'ErdosSwarm.Erdos1022.lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1022.lt_two

/--
info: 'ErdosSwarm.Results.erdos_1022_variants_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1022_variants_lt_two

/--
info: 'ErdosSwarm.Results.erdos_1022' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1022
