import ErdosSwarm.Erdos20LowerF

/-!
# The three-petal sunflower threshold in rank two

`f_two_three` computes the Formal Conjectures threshold `Erdos20.f 2 3 = 7`.

* **Obstruction.** The six edges of two disjoint triangles on `Fin 6` form a family of two-element
  sets with no three-petal sunflower (`twoTriangles_no_sunflower`,
  `exists_two_uniform_six_no_sunflower`). Three of its edges either lie in one triangle, where
  the pairwise intersections are three different points, or two lie in one triangle and meet while
  the third is disjoint from both.
* **Guarantee.** Any seven two-element sets contain a three-petal sunflower
  (`exists_finset_sunflower_three_of_seven_le`, `exists_sunflower_three_of_seven_le`). If some
  point lies on three of the sets, those three form a star with kernel that point. Otherwise every
  point lies on at most two sets, so a set meets at most two others. Greedily choose three
  pairwise disjoint sets: after the first, at least four of the other six miss it; after the
  second, at least one of the remaining three misses both. They form a sunflower with empty
  kernel.

The conversions between `Set` families and finset families are the accepted
`exists_finset_family` (`ErdosSwarm.Erdos20`), used as in `pow_lt_f`.
-/

namespace ErdosSwarm.Erdos20

open Finset

/-- Two distinct two-element sets through a common point meet exactly in that point. -/
private theorem inter_eq_singleton_of_card_two {α : Type*} [DecidableEq α] {A B : Finset α}
    {x : α} (hA : A.card = 2) (hB : B.card = 2) (hxA : x ∈ A) (hxB : x ∈ B) (hne : A ≠ B) :
    A ∩ B = {x} := by
  have hle : (A ∩ B).card ≤ 1 := by
    by_contra h
    apply hne
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h1.symm.trans h2
  have hx : x ∈ A ∩ B := mem_inter.mpr ⟨hxA, hxB⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => card_le_one.mp hle y hy x hx⟩

/-- If every point lies on at most two members of `T`, a two-element member `e` meets at most
two other members. -/
private theorem card_meet_le_two {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    {e : Finset α} (he : e ∈ T) (hcard : e.card = 2)
    (hdeg : ∀ x, (T.filter (x ∈ ·)).card ≤ 2) :
    ((T.erase e).filter (fun A => ¬ Disjoint A e)).card ≤ 2 := by
  obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp hcard
  have hsub : (T.erase {a, b}).filter (fun A => ¬ Disjoint A {a, b}) ⊆
      (T.filter (a ∈ ·)).erase {a, b} ∪ (T.filter (b ∈ ·)).erase {a, b} := by
    intro A hA
    obtain ⟨hAe, hdis⟩ := mem_filter.mp hA
    obtain ⟨hne, hAT⟩ := mem_erase.mp hAe
    obtain ⟨x, hxA, hx⟩ := not_disjoint_iff.mp hdis
    rw [mem_insert, mem_singleton] at hx
    rw [mem_union, mem_erase, mem_erase, mem_filter, mem_filter]
    rcases hx with rfl | rfl
    · exact Or.inl ⟨hne, hAT, hxA⟩
    · exact Or.inr ⟨hne, hAT, hxA⟩
  have ha : ((T.filter (a ∈ ·)).erase {a, b}).card ≤ 1 := by
    have hmem : ({a, b} : Finset α) ∈ T.filter (a ∈ ·) := mem_filter.mpr ⟨he, by simp⟩
    rw [card_erase_of_mem hmem]
    have := hdeg a
    omega
  have hb : ((T.filter (b ∈ ·)).erase {a, b}).card ≤ 1 := by
    have hmem : ({a, b} : Finset α) ∈ T.filter (b ∈ ·) := mem_filter.mpr ⟨he, by simp⟩
    rw [card_erase_of_mem hmem]
    have := hdeg b
    omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 := by omega

/-- **Guarantee.** Seven two-element sets always contain a sunflower with three petals: a star
through a point on three of them, or else three pairwise disjoint sets. -/
theorem exists_finset_sunflower_three_of_seven_le {α : Type*} [DecidableEq α]
    (T : Finset (Finset α)) (hT : ∀ A ∈ T, A.card = 2) (hcard : 7 ≤ T.card) :
    ∃ G ⊆ T, G.card = 3 ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  by_cases hdeg : ∃ x, 3 ≤ (T.filter (x ∈ ·)).card
  · -- A star: three members through the point `x`, with kernel `{x}`.
    obtain ⟨x, hx⟩ := hdeg
    obtain ⟨G, hGsub, hG⟩ := exists_subset_card_eq hx
    refine ⟨G, hGsub.trans (filter_subset _ _), hG, {x}, fun A hA B hB hne => ?_⟩
    obtain ⟨hAT, hxA⟩ := mem_filter.mp (hGsub hA)
    obtain ⟨hBT, hxB⟩ := mem_filter.mp (hGsub hB)
    exact inter_eq_singleton_of_card_two (hT A hAT) (hT B hBT) hxA hxB hne
  · -- Every point lies on at most two members: three pairwise disjoint members, kernel `∅`.
    have hdeg' : ∀ x, (T.filter (x ∈ ·)).card ≤ 2 := fun x => by
      have := not_exists.mp hdeg x
      omega
    obtain ⟨e₁, he₁⟩ : T.Nonempty := card_pos.mp (by omega)
    -- At least four of the other six members miss `e₁`.
    have hD₁ : 4 ≤ ((T.erase e₁).filter (fun A => Disjoint A e₁)).card := by
      have h1 := card_filter_add_card_filter_not (s := T.erase e₁)
        (fun A => Disjoint A e₁)
      have h2 := card_meet_le_two he₁ (hT e₁ he₁) hdeg'
      have h3 := card_erase_of_mem he₁
      omega
    obtain ⟨e₂, he₂⟩ : ((T.erase e₁).filter (fun A => Disjoint A e₁)).Nonempty :=
      card_pos.mp (by omega)
    obtain ⟨he₂e, hd₂₁⟩ := mem_filter.mp he₂
    obtain ⟨hne₂₁, he₂T⟩ := mem_erase.mp he₂e
    -- At least one of the remaining three of them misses `e₂` as well.
    have hD₂ : 1 ≤ ((((T.erase e₁).filter (fun A => Disjoint A e₁)).erase e₂).filter
        (fun A => Disjoint A e₂)).card := by
      have h1 := card_filter_add_card_filter_not
        (s := ((T.erase e₁).filter (fun A => Disjoint A e₁)).erase e₂) (fun A => Disjoint A e₂)
      have h2 := card_meet_le_two he₂T (hT e₂ he₂T) hdeg'
      have h3 : ((((T.erase e₁).filter (fun A => Disjoint A e₁)).erase e₂).filter
          (fun A => ¬ Disjoint A e₂)).card ≤
          ((T.erase e₂).filter (fun A => ¬ Disjoint A e₂)).card :=
        card_le_card (filter_subset_filter _
          (erase_subset_erase _ ((filter_subset _ _).trans (erase_subset _ _))))
      have h4 := card_erase_of_mem he₂
      omega
    obtain ⟨e₃, he₃⟩ : ((((T.erase e₁).filter (fun A => Disjoint A e₁)).erase e₂).filter
        (fun A => Disjoint A e₂)).Nonempty := card_pos.mp (by omega)
    obtain ⟨he₃e, hd₃₂⟩ := mem_filter.mp he₃
    obtain ⟨hne₃₂, he₃D⟩ := mem_erase.mp he₃e
    obtain ⟨he₃e', hd₃₁⟩ := mem_filter.mp he₃D
    obtain ⟨hne₃₁, he₃T⟩ := mem_erase.mp he₃e'
    refine ⟨{e₁, e₂, e₃}, ?_, card_eq_three.mpr ⟨e₁, e₂, e₃, hne₂₁.symm, hne₃₁.symm,
      hne₃₂.symm, rfl⟩, ∅, ?_⟩
    · intro A hA
      rw [mem_insert, mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      exacts [he₁, he₂T, he₃T]
    · intro A hA B hB hne
      rw [mem_insert, mem_insert, mem_singleton] at hA hB
      rw [← disjoint_iff_inter_eq_empty]
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact hd₂₁ | exact hd₂₁.symm
          | exact hd₃₁ | exact hd₃₁.symm
          | exact hd₃₂ | exact hd₃₂.symm

/-- **Guarantee**, for the `Set` families of `Erdos20.f`: seven two-element sets contain a
three-petal sunflower. -/
theorem exists_sunflower_three_of_seven_le {α : Type} {F : Set (Set α)}
    (hu : ∀ A ∈ F, A.ncard = 2) (hF : 7 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S := by
  classical
  obtain ⟨T, hTcard, hTmem⟩ := exists_finset_family (by decide : 0 < 2) (by omega) hu
  have hTu (A : Finset α) (hA : A ∈ T) : A.card = 2 := by
    simpa only [Set.ncard_coe_finset] using hu _ ((hTmem A).mp hA)
  obtain ⟨G, hGT, hG, K, hK⟩ :=
    exists_finset_sunflower_three_of_seven_le T hTu (by rwa [hTcard])
  refine ⟨((↑) : Finset α → Set α) '' (G : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (hTmem A).mp (hGT hA)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hG]
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    rw [← Finset.coe_inter, hK A hA B hB (fun heq => hne (congrArg _ heq))]

/-- The six edges of two disjoint triangles, `{0, 1, 2}` and `{3, 4, 5}`, on `Fin 6`. -/
def twoTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}

theorem twoTriangles_card : twoTriangles.card = 6 := by decide

theorem twoTriangles_uniform : ∀ A ∈ twoTriangles, A.card = 2 := by decide

/-- **Obstruction.** No three edges of two disjoint triangles form a sunflower. -/
theorem twoTriangles_no_sunflower :
    ¬ ∃ G ⊆ twoTriangles, G.card = 3 ∧ ∃ K : Finset (Fin 6),
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  rintro ⟨G, hGT, hG, K, hK⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hG
  have ha : a ∈ ({a, b, c} : Finset (Finset (Fin 6))) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Finset (Fin 6))) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Finset (Fin 6))) := by simp
  -- Equal kernels for the pairs `ab`, `ac` and `bc` fail for every three distinct edges.
  have key : ∀ a ∈ twoTriangles, ∀ b ∈ twoTriangles, ∀ c ∈ twoTriangles,
      a ≠ b → a ≠ c → b ≠ c → a ∩ b = a ∩ c → a ∩ b = b ∩ c → False := by decide +kernel
  exact key a (hGT ha) b (hGT hb) c (hGT hc) hab hac hbc
    ((hK a ha b hb hab).trans (hK a ha c hc hac).symm)
    ((hK a ha b hb hab).trans (hK b hb c hc hbc).symm)

/-- **Obstruction**, for the `Set` families of `Erdos20.f`: six two-element sets on `Fin 6` with
no three-petal sunflower. -/
theorem exists_two_uniform_six_no_sunflower :
    ∃ F : Set (Set (Fin 6)), (∀ A ∈ F, A.ncard = 2) ∧ F.ncard = 6 ∧
      ¬ ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S := by
  classical
  have hu : ∀ A ∈ ((↑) : Finset (Fin 6) → Set (Fin 6)) '' (twoTriangles : Set (Finset (Fin 6))),
      A.ncard = 2 := by
    rintro _ ⟨A, hA, rfl⟩
    rw [Set.ncard_coe_finset]
    exact twoTriangles_uniform A hA
  refine ⟨_, hu, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      twoTriangles_card]
  · rintro ⟨S, hSF, hScard, K, hK⟩
    -- Pull the petals and their common intersection back to finsets.
    obtain ⟨G, hGcard, hGmem⟩ := exists_finset_family (by decide : 0 < 2)
      (by omega : 0 < S.ncard) (fun A hA => hu A (hSF hA))
    apply twoTriangles_no_sunflower
    refine ⟨G, ?_, hGcard.trans hScard, K.toFinset, ?_⟩
    · intro A hA
      obtain ⟨B, hB, heq⟩ := hSF ((hGmem A).mp hA)
      exact Finset.coe_injective heq ▸ hB
    · intro A hA B hB hne
      apply Finset.coe_injective
      simpa only [Finset.coe_inter, Set.coe_toFinset] using
        hK ((hGmem A).mp hA) ((hGmem B).mp hB) (Finset.coe_injective.ne hne)

/-- **Erdős #20, rank two, three petals.** The Formal Conjectures threshold is
`Erdos20.f 2 3 = 7`: six edges of two disjoint triangles carry no three-petal sunflower, and
every seven two-element sets do. -/
theorem f_two_three : _root_.Erdos20.f 2 3 = 7 := by
  apply le_antisymm
  · apply Nat.sInf_le
    intro α F ⟨hu, hF⟩
    exact exists_sunflower_three_of_seven_le hu hF
  · change 7 ≤ sInf _
    apply le_csInf
    · refine ⟨7, ?_⟩
      intro α F ⟨hu, hF⟩
      exact exists_sunflower_three_of_seven_le hu hF
    · intro m hm
      by_contra hlt
      obtain ⟨F, hu, hcard, hfree⟩ := exists_two_uniform_six_no_sunflower
      exact hfree (hm F ⟨hu, by omega⟩)

end ErdosSwarm.Erdos20
