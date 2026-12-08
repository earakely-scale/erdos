import ErdosSwarm

/-! Check the thirteen-member upper bound `f 5 ≤ 13` for Erdős #21 through the root import. -/

example : Erdos21.f 5 ≤ 13 := ErdosSwarm.Erdos21.f_five_le

/-- The thirteen sets of the witness form an Erdős–Lovász family of order five: they have five
points each, pairwise intersect, and every set of at most four points misses one of them. -/
example : Erdos21.IsErdosLovaszFamily 5
    {{0, 1, 2, 3, 4}, {1, 7, 9, 13, 14}, {3, 9, 10, 12, 13}, {2, 5, 12, 14, 15},
     {0, 4, 7, 10, 14}, {1, 2, 8, 10, 11}, {0, 6, 9, 11, 15}, {3, 5, 6, 7, 8},
     {3, 10, 14, 15, 16}, {4, 6, 8, 13, 15}, {4, 5, 11, 13, 16}, {1, 6, 7, 12, 16},
     {0, 8, 9, 12, 16}} := by
  refine ⟨by decide, by decide, fun S hS => ?_⟩
  obtain ⟨T, hST, hT, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.inter_subset_right : S ∩ Finset.range 17 ⊆ Finset.range 17)
    ((Finset.card_le_card Finset.inter_subset_left).trans hS)
    (by decide : 4 ≤ (Finset.range 17).card)
  have miss : ∀ T ∈ (Finset.range 17).powersetCard 4, ∃ A ∈
      ({{0, 1, 2, 3, 4}, {1, 7, 9, 13, 14}, {3, 9, 10, 12, 13}, {2, 5, 12, 14, 15},
        {0, 4, 7, 10, 14}, {1, 2, 8, 10, 11}, {0, 6, 9, 11, 15}, {3, 5, 6, 7, 8},
        {3, 10, 14, 15, 16}, {4, 6, 8, 13, 15}, {4, 5, 11, 13, 16}, {1, 6, 7, 12, 16},
        {0, 8, 9, 12, 16}} : Finset (Finset ℕ)), Disjoint T A := by decide +kernel
  obtain ⟨A, hA, hTA⟩ := miss T (Finset.mem_powersetCard.mpr ⟨hT, hcard⟩)
  have support : ∀ A ∈ ({{0, 1, 2, 3, 4}, {1, 7, 9, 13, 14}, {3, 9, 10, 12, 13},
      {2, 5, 12, 14, 15}, {0, 4, 7, 10, 14}, {1, 2, 8, 10, 11}, {0, 6, 9, 11, 15},
      {3, 5, 6, 7, 8}, {3, 10, 14, 15, 16}, {4, 6, 8, 13, 15}, {4, 5, 11, 13, 16},
      {1, 6, 7, 12, 16}, {0, 8, 9, 12, 16}} : Finset (Finset ℕ)), A ⊆ Finset.range 17 := by
    decide
  refine ⟨A, hA, Finset.disjoint_left.mpr fun x hxS hxA => ?_⟩
  exact Finset.disjoint_left.mp hTA (hST (Finset.mem_inter.mpr ⟨hxS, support A hA hxA⟩)) hxA

/-- The witness has thirteen members. -/
example : ({{0, 1, 2, 3, 4}, {1, 7, 9, 13, 14}, {3, 9, 10, 12, 13}, {2, 5, 12, 14, 15},
    {0, 4, 7, 10, 14}, {1, 2, 8, 10, 11}, {0, 6, 9, 11, 15}, {3, 5, 6, 7, 8},
    {3, 10, 14, 15, 16}, {4, 6, 8, 13, 15}, {4, 5, 11, 13, 16}, {1, 6, 7, 12, 16},
    {0, 8, 9, 12, 16}} : Finset (Finset ℕ)).card = 13 := by
  decide

#print axioms ErdosSwarm.Erdos21.f_five_le
