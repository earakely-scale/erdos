import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

/-!
# Three-edge covers of `K₅`

A three-edge cover of `K₅` is a set of three edges of the complete graph on `Fin 5` whose
union is every vertex. There are thirty of them: one vertex has degree two and the other four
have degree one, so each cover is a path of length two together with a disjoint edge.

The main result says that any three covers `A`, `B`, `C` (repeats allowed) have a common
cover `D` sharing an edge with each. This is the finite step in the structural argument for the
lower half of Tripathi's value `Erdos21.f 4 = 9`.

The proof splits on how the three covers meet.
* Any two edges lie in a common cover (`exists_cover_of_edges`, kernel-checked over the
  `10 × 10` pairs of edges). So if two of `A`, `B`, `C` share an edge `e`, a cover through `e`
  and an edge of the third one works.
* For pairwise disjoint covers, a kernel computation over the pairwise disjoint triples finds `D`
  (`exists_cover_of_pairwise_disjoint`).
-/

namespace ErdosSwarm.Erdos21

/-- The three-edge covers of the complete graph on `Fin 5`: sets of three two-element subsets
of `Fin 5` whose union is all of `Fin 5`. -/
def kFiveCovers : Finset (Finset (Finset (Fin 5))) :=
  (((Finset.univ : Finset (Fin 5)).powersetCard 2).powersetCard 3).filter
    (fun C => C.biUnion id = Finset.univ)

/-- There are thirty three-edge covers of `K₅`. -/
theorem kFiveCovers_card : kFiveCovers.card = 30 := by
  decide +kernel

/-- Any two edges of `K₅` (equal or not) lie in a common three-edge cover. -/
theorem exists_cover_of_edges :
    ∀ e ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      ∀ f ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
        ∃ D ∈ kFiveCovers, e ∈ D ∧ f ∈ D := by
  decide +kernel

/-- Three pairwise edge-disjoint three-edge covers of `K₅` have a common cover meeting each. -/
theorem exists_cover_of_pairwise_disjoint :
    ∀ A ∈ kFiveCovers, ∀ B ∈ kFiveCovers, Disjoint A B →
      ∀ C ∈ kFiveCovers, Disjoint A C → Disjoint B C →
        ∃ D ∈ kFiveCovers, (D ∩ A).Nonempty ∧ (D ∩ B).Nonempty ∧ (D ∩ C).Nonempty := by
  decide +kernel

/-- Every member of a three-edge cover is an edge of `K₅`. -/
theorem mem_powersetCard_of_mem_kFiveCovers {X : Finset (Finset (Fin 5))}
    (hX : X ∈ kFiveCovers) {e : Finset (Fin 5)} (he : e ∈ X) :
    e ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1 he

/-- A three-edge cover is nonempty. -/
theorem nonempty_of_mem_kFiveCovers {X : Finset (Finset (Fin 5))} (hX : X ∈ kFiveCovers) :
    X.Nonempty :=
  Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2]; decide)

/-- If two of three covers share an edge `e` and `f` is an edge of the third, a cover through
`e` and `f` meets all three. -/
theorem exists_cover_of_shared_edge {X Y Z : Finset (Finset (Fin 5))} (hX : X ∈ kFiveCovers)
    (hZ : Z ∈ kFiveCovers) {e : Finset (Fin 5)} (he : e ∈ X ∩ Y) :
    ∃ D ∈ kFiveCovers, (D ∩ X).Nonempty ∧ (D ∩ Y).Nonempty ∧ (D ∩ Z).Nonempty := by
  obtain ⟨heX, heY⟩ := Finset.mem_inter.mp he
  obtain ⟨f, hf⟩ := nonempty_of_mem_kFiveCovers hZ
  obtain ⟨D, hD, heD, hfD⟩ := exists_cover_of_edges e (mem_powersetCard_of_mem_kFiveCovers hX heX)
    f (mem_powersetCard_of_mem_kFiveCovers hZ hf)
  exact ⟨D, hD, ⟨e, Finset.mem_inter.mpr ⟨heD, heX⟩⟩, ⟨e, Finset.mem_inter.mpr ⟨heD, heY⟩⟩,
    ⟨f, Finset.mem_inter.mpr ⟨hfD, hf⟩⟩⟩

/-- Any three three-edge covers of `K₅` (repeats allowed) have a common three-edge cover
sharing an edge with each of them. -/
theorem exists_kFiveCover_meeting_three :
    ∀ A ∈ kFiveCovers, ∀ B ∈ kFiveCovers, ∀ C ∈ kFiveCovers, ∃ D ∈ kFiveCovers,
      (D ∩ A).Nonempty ∧ (D ∩ B).Nonempty ∧ (D ∩ C).Nonempty := by
  intro A hA B hB C hC
  by_cases hAB : (A ∩ B).Nonempty
  · obtain ⟨e, he⟩ := hAB
    exact exists_cover_of_shared_edge hA hC he
  by_cases hAC : (A ∩ C).Nonempty
  · obtain ⟨e, he⟩ := hAC
    obtain ⟨D, hD, h1, h2, h3⟩ := exists_cover_of_shared_edge hA hB he
    exact ⟨D, hD, h1, h3, h2⟩
  by_cases hBC : (B ∩ C).Nonempty
  · obtain ⟨e, he⟩ := hBC
    obtain ⟨D, hD, h1, h2, h3⟩ := exists_cover_of_shared_edge hB hA he
    exact ⟨D, hD, h3, h1, h2⟩
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hAB hAC hBC
  exact exists_cover_of_pairwise_disjoint A hA B hB hAB C hC hAC hBC

end ErdosSwarm.Erdos21
