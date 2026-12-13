import ErdosSwarm

/-!
Fixture for Erdős #611, `variants.bollobas_erdos_sharp`: for `m ≥ 2` some graph on `m²` vertices
has all maximal cliques of size at least `m² + 2 - 2m` and clique transversal number at least `2`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos611.erdos_611.variants.bollobas_erdos_sharp :=
  ErdosSwarm.Results.erdos_611_variants_bollobas_erdos_sharp

example : type_of% @_root_.Erdos611.erdos_611.variants.bollobas_erdos_sharp :=
  ErdosSwarm.Erdos611.bollobas_erdos_sharp

open Filter

namespace Erdos611

-- the FC statement, token for token (FC 611.lean:105-108, inside `namespace Erdos611`, under
-- FC's `open Filter`)
example :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber :=
  ErdosSwarm.Results.erdos_611_variants_bollobas_erdos_sharp

end Erdos611

open ErdosSwarm.Erdos611 SimpleGraph

-- the instance `m = 3`: nine vertices, maximal cliques of size at least `5`
example : ∃ G : SimpleGraph (Fin (3 ^ 2)),
    Erdos611.AllMaximalCliquesAtLeast G ((3 : ℝ) ^ 2 + 2 - 2 * (3 : ℝ)) ∧
      2 ≤ G.cliqueTransversalNumber :=
  ErdosSwarm.Results.erdos_611_variants_bollobas_erdos_sharp 3 (by norm_num)

-- adjacency in `Gr 3`: two leaves in different rows are adjacent, a hub is not adjacent to its
-- own leaves or to another hub, and it is adjacent to the leaves of other rows
example : (Gr 3).Adj (0, 1) (1, 0) := by simp [Gr]
example : (Gr 3).Adj (0, 1) (0, 2) := by simp [Gr]
example : ¬ (Gr 3).Adj (0, 0) (0, 1) := by simp [Gr]
example : ¬ (Gr 3).Adj (0, 0) (1, 1) := by simp [Gr]
example : (Gr 3).Adj (0, 0) (1, 2) := by simp [Gr]

-- every maximal clique on `Fin 3 × Fin 3` has at least `9 + 2 - 6 = 5` vertices
example {S : Finset (Fin 3 × Fin 3)}
    (hS : Maximal (fun T : Finset (Fin 3 × Fin 3) =>
      (G (m := 3) (Equiv.refl _)).IsClique (T : Set (Fin 3 × Fin 3))) S) :
    5 ≤ S.card := by
  have := card_le_of_maximal (Equiv.refl (Fin 3 × Fin 3)) (by norm_num) hS
  omega

-- each vertex of `Fin 2 × Fin 2` is missed by a maximal clique with at least two vertices
example (v : Fin 2 × Fin 2) : ∃ s, (G (Equiv.refl _)).IsBigMaximalClique s ∧ v ∉ s :=
  exists_avoiding (Equiv.refl _) le_rfl v

example : 2 ≤ (G (Equiv.refl (Fin 2 × Fin 2))).cliqueTransversalNumber :=
  two_le_cliqueTransversalNumber _ le_rfl

/--
info: 'ErdosSwarm.Results.erdos_611_variants_bollobas_erdos_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_611_variants_bollobas_erdos_sharp
