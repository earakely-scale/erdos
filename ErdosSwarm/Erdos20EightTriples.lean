import ErdosSwarm.Erdos20FaceTags

/-!
# A packing of 26 triples on eight points

The size of the ground set rules out three disjoint triples and four
petals with singleton core. It remains to check that every pair occurs
at most three times. Adding a disjoint star gives 36 triples.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

namespace Pack

theorem triples_on_eight {I α : Type} [Fintype I] [Fintype α] [DecidableEq α]
    (A : I → Finset α) (small : Fintype.card α ≤ 8) (size : ∀ i, (A i).card = 3)
    (pairs : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ A i ∧ y ∈ A i).card ≤ 3) :
    (∀ S, Flower A S → S.card < 4) ∧ (∀ S, Matching A S → S.card ≤ 2) := by
  have bound (S : Finset I) (m : Matching A S) : S.card ≤ 2 := by
    have dis : (S : Set I).PairwiseDisjoint A :=
      fun i hi j hj ne => disjoint_left.mpr fun x hx hy => ne (m x i hi j hj hx hy)
    have c := (S.biUnion A).card_le_univ
    rw [card_biUnion dis] at c
    simp only [size, sum_const, smul_eq_mul] at c
    omega
  refine ⟨?_, bound⟩
  intro S h
  by_cases m : Matching A S
  · exact (bound S m).trans_lt (by decide)
  unfold Matching at m
  push Not at m
  obtain ⟨x,i,hi,j,hj,xi,xj,ne⟩ := m
  have all := h x i hi j hj ne xi xj
  by_contra! big
  have dis : (S : Set I).PairwiseDisjoint (fun u => (A u).erase x) := by
    intro u hu v hv neq
    apply disjoint_left.mpr
    intro y yu yv
    obtain ⟨yx,yu⟩ := mem_erase.mp yu
    have both := h y u hu v hv neq yu (mem_erase.mp yv).2
    have sub : S ⊆ univ.filter fun l => y ∈ A l ∧ x ∈ A l :=
      fun l hl => mem_filter.mpr ⟨mem_univ _, both l hl, all l hl⟩
    exact big.not_gt ((card_le_card sub).trans_lt ((pairs y x yx).trans_lt (by decide)))
  have sub : (S.biUnion fun u => (A u).erase x) ⊆ univ.erase x := by
    intro y hy
    obtain ⟨u,_,yu⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp yu).1, mem_univ _⟩
  have c := card_le_card sub
  rw [card_biUnion dis, card_erase_of_mem (mem_univ x), card_univ,
    sum_const_nat (m := 2) (fun u hu => by rw [card_erase_of_mem (all u hu), size])] at c
  omega

/-- A simple triple packing of index three. -/
def eightTriples : Fin 26 → Finset (Fin 8) :=
  ![{0,1,3}, {0,1,4}, {0,1,6}, {0,2,3}, {0,2,4}, {0,2,7}, {0,4,5},
    {0,5,6}, {0,5,7}, {0,6,7}, {1,2,4}, {1,2,6}, {1,2,7}, {1,3,5},
    {1,3,7}, {1,5,6}, {1,5,7}, {2,3,5}, {2,3,6}, {2,4,5}, {2,5,7},
    {3,4,6}, {3,4,7}, {3,6,7}, {4,5,6}, {4,6,7}]

theorem eightTriples_spec :
    Function.Injective eightTriples ∧ (∀ i, (eightTriples i).card = 3) ∧
      (∀ S, Flower eightTriples S → S.card < 4) ∧
      (∀ S, Matching eightTriples S → S.card ≤ 2) := by
  have size : ∀ i, (eightTriples i).card = 3 := by decide +kernel
  refine ⟨?_, size, triples_on_eight eightTriples (by decide) size ?_⟩
  · intro i j
    exact (show ∀ i j, eightTriples i = eightTriples j → i = j by decide +kernel) _ _
  · decide +kernel

theorem twentySix : Pack 4 2 3 26 :=
  ⟨_, _, inferInstance, eightTriples, Fintype.card_fin _, eightTriples_spec⟩

end Pack

theorem thirty_six_lt_f_three_four : 36 < f 3 4 := by
  have ten : Pack 4 3 2 10 :=
    Pack.star (s := 3) (by decide) Pack.seven (Pack.singletons (by decide))
  exact (Pack.star (s := 3) (by decide) Pack.twentySix ten).lt_f (by decide) (by decide)

end ErdosSwarm.Erdos20
