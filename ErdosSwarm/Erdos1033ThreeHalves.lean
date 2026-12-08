import FormalConjectures.ErdosProblems.«1033»

/-!
# Erdős #1033: no triangle needs degree sum `3n/2`

Erdős [Er82e] asked whether `h(n) ≥ 3n/2`. A single 23-vertex graph answers no.

`G` is `K_{14,9}` plus a perfect matching `{0,1}, {2,3}, …, {12,13}` on the 14-side `A`, with
`B = {14, …, 22}`. It has `14·9 + 7 = 133` edges, and `23² = 529 < 532 = 4·133`. Vertices of `A`
have degree `9 + 1 = 10` and vertices of `B` have degree `14`. `B` is independent and `A` spans
only a matching, so every triangle is a matched pair of `A` plus one vertex of `B`. Its degree
sum is `10 + 10 + 14 = 34`, and `2·34 = 68 < 69 = 3·23`.
-/

namespace ErdosSwarm.Erdos1033

open Finset

/-- `K_{14,9}` on `A = {0, …, 13}` and `B = {14, …, 22}`, plus the matching `{2i, 2i+1}` on `A`. -/
def threeHalvesGraph : SimpleGraph (Fin 23) where
  Adj i j := i ≠ j ∧ (i.val < 14 ∨ j.val < 14) ∧ (i.val < 14 → j.val < 14 → i.val / 2 = j.val / 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, fun hj hi => (h.2.2 hi hj).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel threeHalvesGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val < 14 ∨ j.val < 14) ∧
    (i.val < 14 → j.val < 14 → i.val / 2 = j.val / 2)))

/-- Vertices of `A` have degree `10` and vertices of `B` have degree `14`. -/
theorem degree_threeHalvesGraph (v : Fin 23) :
    threeHalvesGraph.degree v = if v.val < 14 then 10 else 14 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

/-- `threeHalvesGraph` has `133` edges. -/
theorem card_edgeFinset_threeHalvesGraph : #threeHalvesGraph.edgeFinset = 133 := by
  have h := threeHalvesGraph.sum_degrees_eq_twice_card_edges
  simp only [degree_threeHalvesGraph] at h
  have : (∑ v : Fin 23, if v.val < 14 then 10 else 14) = 266 := by decide
  omega

/-- Every triangle of `threeHalvesGraph` has degree sum `34`, less than `3·23/2`. -/
theorem two_mul_sum_degree_lt_of_isNClique {t : Finset (Fin 23)}
    (ht : threeHalvesGraph.IsNClique 3 t) :
    2 * ∑ v ∈ t, threeHalvesGraph.degree v < 3 * 23 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  rw [Finset.sum_insert (by simp [hab.ne, hac.ne]), Finset.sum_pair hbc.ne]
  simp only [degree_threeHalvesGraph]
  clear ht
  revert a b c
  decide +kernel

/-- **Erdős #1033, `h(n) ≥ 3n/2` fails.** At `n = 23`, `threeHalvesGraph` has more than `n²/4`
edges, and every triangle has degree sum below `3n/2`. -/
theorem three_halves :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v := by
  intro h
  obtain ⟨t, ht, hle⟩ := h 23 threeHalvesGraph (by rw [card_edgeFinset_threeHalvesGraph]; norm_num)
  exact absurd hle (not_le.mpr (two_mul_sum_degree_lt_of_isNClique ht))

end ErdosSwarm.Erdos1033
