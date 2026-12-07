import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Erdős #944: small independent sets rule out few colours

If every independent set of a finite graph `G` has at most `m` vertices and `G` has more than
`m * c` vertices, then `G` has no `c`-colouring: the `c` colour classes of a colouring would be
independent sets partitioning the vertex set, so `|V| ≤ c * m`.

This is the counting step behind the lower bound of the Lattanzio construction for Erdős #944
(`α ≤ 4` on `4ab + 1` vertices forces `χ ≥ ab + 1`), and it applies to any finite #944
construction. It is a supporting lemma, not progress on `erdos_944` itself.
-/

universe u

namespace ErdosSwarm.Erdos944

open SimpleGraph

/-- A finite graph whose independent sets have at most `m` vertices, on more than `m * c`
vertices, is not `c`-colourable. -/
theorem not_colorable_of_indep_card_le {V : Type u} [Fintype V] (G : SimpleGraph V) {m c : ℕ}
    (hα : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m)
    (hcard : m * c < Fintype.card V) : ¬ G.Colorable c := by
  classical
  rintro ⟨col⟩
  -- the colour classes partition the vertex set
  have hsum : Fintype.card V =
      ∑ i : Fin c, (Finset.univ.filter (fun v => col v = i)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (by simp)
  -- each colour class is independent, so it has at most `m` vertices
  have hle : ∀ i : Fin c, (Finset.univ.filter (fun v => col v = i)).card ≤ m := by
    intro i
    apply hα
    intro x hx y hy _ hadj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact col.valid hadj (hx.trans hy.symm)
  have hsum_le := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin c))) => hle i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  rw [mul_comm] at hsum_le
  omega

/-- A sanity check: the complete graph on five vertices has only singleton independent sets,
so it is not `4`-colourable. -/
example : ¬ (⊤ : SimpleGraph (Fin 5)).Colorable 4 := by
  refine not_colorable_of_indep_card_le (⊤ : SimpleGraph (Fin 5)) (m := 1) ?_ (by simp)
  intro s hs
  exact Finset.card_le_one.mpr fun a ha b hb => by
    by_contra hab
    exact hs ha hb hab (by simpa using hab)

end ErdosSwarm.Erdos944
