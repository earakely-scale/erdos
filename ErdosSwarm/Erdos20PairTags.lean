import ErdosSwarm.Erdos20Packing

/-!
# Attaching singletons and pairs

This is the two-point case of Theorem 3.1 of Axante, Budala, Chitic,
Dumitru and Nacu (https://arxiv.org/abs/2609.06175), also allowing a
rank-zero second family. Among s fresh tags take all s singletons and
floor(s/2) disjoint pairs. The two kinds of tails use disjoint supports.
-/

namespace ErdosSwarm.Erdos20.Pack

open Finset

variable {s a b n : ℕ}

private def pair (i : Fin (s / 2)) : Finset (Fin s) :=
  {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}

private theorem pair_card (i : Fin (s / 2)) : (pair i).card = 2 := by
  unfold pair
  rw [card_insert_of_notMem, card_singleton]
  simp [Fin.ext_iff]

private theorem pair_eq {i j : Fin (s / 2)} {x : Fin s}
    (hi : x ∈ pair i) (hj : x ∈ pair j) : i = j := by
  simp only [pair, mem_insert, mem_singleton, Fin.ext_iff] at hi hj
  omega

/-- Counting nonoverlapping tags. A pair uses one extra tag. -/
private theorem charge {I : Type} {T : I → Finset (Fin s)} {S : Finset I}
    (pos : ∀ i, 1 ≤ (T i).card) (m : Matching T S) :
    S.card ≤ s ∧ (∀ i ∈ S, 1 < (T i).card → S.card < s) := by
  have bound : ∑ i ∈ S, (T i).card ≤ s := by
    have dis : (S : Set I).PairwiseDisjoint T := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun x hx hy => ne (m x i hi j hj hx hy)
    rw [← card_biUnion dis]
    simpa using (S.biUnion T).card_le_univ
  have one : ∑ _i ∈ S, 1 = S.card := by simp
  constructor
  · rw [← one]
    exact (sum_le_sum fun i _ => pos i).trans bound
  · intro i hi h
    rw [← one]
    exact lt_of_lt_of_le (sum_lt_sum (fun j _ => pos j) ⟨i, hi, h⟩) bound

/-- A matching projects injectively if all the tails have positive size. -/
private theorem project_match {I P α : Type} {A : I → Finset α} {S : Finset (P × I)}
    (pos : ∀ i, (A i).Nonempty) (ma : ∀ U, Matching A U → U.card ≤ s - 1)
    (m : Matching (fun p : P × I => A p.2) S) : S.card ≤ s - 1 := by
  classical
  have inj : Set.InjOn Prod.snd (S : Set (P × I)) := by
    intro i hi j hj e
    obtain ⟨x, hx⟩ := pos i.2
    exact m x i hi j hj hx (by change x ∈ A j.2; rwa [← show i.2 = j.2 from e])
  rw [← card_image_of_injOn inj]
  apply ma
  intro x i hi j hj hx hy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  exact congrArg Prod.snd (m x u hu v hv hx hy)

/-- With the first coordinate fixed, a sunflower projects to one of the same size. -/
private theorem project_flower {I P α : Type} {A : I → Finset α} {S : Finset (P × I)}
    (fa : ∀ U, Flower A U → U.card < s + 1)
    (same : ∀ i ∈ S, ∀ j ∈ S, i.1 = j.1)
    (h : Flower (fun p : P × I => A p.2) S) : S.card < s + 1 := by
  classical
  have inj : Set.InjOn Prod.snd (S : Set (P × I)) :=
    fun i hi j hj e => Prod.ext (same i hi j hj) e
  rw [← card_image_of_injOn inj]
  apply fa
  intro x i hi j hj ne hx hy l hl
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hl
  exact h x u hu v hv (fun e => ne (congrArg Prod.snd e)) hx hy w hw

/-- Pair tags preserve a spare matching slot, even with the empty set as second tail. -/
theorem pairTags (hs : 2 ≤ s) (ha : Pack (s + 1) (s - 1) (n + 1) a) (hb : Pack (s + 1) s n b) :
    Pack (s + 1) (s - 1) (n + 2) (s * a + s / 2 * b) := by
  classical
  obtain ⟨α, I, fi, A, rfl, ia, ua, fa, ma⟩ := ha
  obtain ⟨β, J, fj, B, rfl, ib, ub, fb, -⟩ := hb
  let L := Fin s × I
  let R := Fin (s / 2) × J
  let T : L ⊕ R → Finset (Fin s) := Sum.elim (fun i => {i.1}) (fun j => pair j.1)
  let D : L ⊕ R → Finset (α ⊕ β) := Sum.elim
    (fun i => (A i.2).disjSum ∅) (fun j => disjSum ∅ (B j.2))
  let C := fun i => (T i).disjSum (D i)
  have pos (i) : 1 ≤ (T i).card := by cases i <;> simp [T, pair_card]
  have tail (i) : (A i).Nonempty := card_pos.mp (by rw [ua]; omega)
  have matchLeft (S : Finset (L ⊕ R)) (h : Matching C S) : S.toLeft.card ≤ s - 1 := by
    refine project_match tail ma ?_
    intro x i hi j hj hx hy
    exact Sum.inl.inj (h (.inr (.inl x)) _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
      (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hx))
      (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy)))
  refine ⟨_, _, inferInstance, C, by simp [L, R], ?_, ?_, ?_, ?_⟩
  · intro i j e
    have t : T i = T j := by
      ext x
      simpa [C] using (show Sum.inl x ∈ C i ↔ Sum.inl x ∈ C j by rw [e])
    have d : D i = D j := by
      ext x
      simpa [C] using (show Sum.inr x ∈ C i ↔ Sum.inr x ∈ C j by rw [e])
    have u := congrArg card t
    rcases i with i|i <;> rcases j with j|j
    · refine congrArg Sum.inl (Prod.ext (by simpa [T] using t) (ia ?_))
      ext x
      simpa [D] using (show Sum.inl x ∈ D (.inl i) ↔ Sum.inl x ∈ D (.inl j) by rw [d])
    · simp [T, pair_card] at u
    · simp [T, pair_card] at u
    · obtain ⟨x, hx⟩ := card_pos.mp (pos (.inr i))
      refine congrArg Sum.inr (Prod.ext (pair_eq hx (t ▸ hx : x ∈ T (.inr j))) (ib ?_))
      ext y
      simpa [D] using (show Sum.inr y ∈ D (.inr i) ↔ Sum.inr y ∈ D (.inr j) by rw [d])
  · rintro (i|j) <;> simp [C, D, T, pair_card, ua, ub] <;> omega
  · intro S h
    by_contra! big
    -- A tag occurs at least twice, hence everywhere.
    have common : ∃ x, ∀ i ∈ S, x ∈ T i := by
      by_contra no
      have m : Matching T S := by
        intro x i hi j hj hx hy
        by_contra ne
        apply no
        refine ⟨x, fun l hl => inl_mem_disjSum.mp (h (.inl x) i hi j hj ne
          (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hy) l hl)⟩
      have := (charge pos m).1
      omega
    obtain ⟨x, hx⟩ := common
    have left (i) (hi : i ∈ S.toLeft) : x = i.1 := mem_singleton.mp (hx _ (mem_toLeft.mp hi))
    have right (i) (hi : i ∈ S.toRight) : x ∈ pair i.1 := hx _ (mem_toRight.mp hi)
    have eq (i) (hi : i ∈ S.toRight) (j) (hj : j ∈ S.toRight) : i.1 = j.1 :=
      pair_eq (right i hi) (right j hj)
    rw [← card_toLeft_add_card_toRight] at big
    by_cases l : S.toLeft.Nonempty
    · by_cases r : S.toRight.Nonempty
      · obtain ⟨u, hu⟩ := l
        obtain ⟨v, hv⟩ := r
        -- Two pair tags would put both their points into a singleton.
        have small : S.toRight.card ≤ 1 := by
          apply card_le_one.mpr
          intro i hi j hj
          by_contra ne
          have sub : pair i.1 ⊆ T (.inl u) := by
            intro y hy
            have hz : y ∈ pair j.1 := by rwa [← eq i hi j hj]
            exact inl_mem_disjSum.mp (h (.inl y) _ (mem_toRight.mp hi)
              _ (mem_toRight.mp hj) (Sum.inr_injective.ne ne)
              (inl_mem_disjSum.mpr hy) (inl_mem_disjSum.mpr hz) _ (mem_toLeft.mp hu))
          have := card_le_card sub
          simp [T, pair_card] at this
        have le : S.toLeft.card ≤ s - 1 := by
          refine project_match tail ma ?_
          intro y i hi j hj hy hz
          by_contra ne
          have := h (.inr (.inl y)) _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
            (Sum.inl_injective.ne ne) (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy))
            (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hz)) _ (mem_toRight.mp hv)
          simp [C, D] at this
        omega
      · rw [not_nonempty_iff_eq_empty.mp r, card_empty, add_zero] at big
        apply big.not_gt
        refine project_flower fa (fun i hi j hj => (left i hi).symm.trans (left j hj)) ?_
        intro y i hi j hj ne hy hz l hl
        exact inl_mem_disjSum.mp (inr_mem_disjSum.mp (h (.inr (.inl y))
          _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj) (Sum.inl_injective.ne ne)
          (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy))
          (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hz)) _ (mem_toLeft.mp hl)))
    · rw [not_nonempty_iff_eq_empty.mp l, card_empty, zero_add] at big
      apply big.not_gt
      refine project_flower fb eq ?_
      intro y i hi j hj ne hy hz l hl
      exact inr_mem_disjSum.mp (inr_mem_disjSum.mp (h (.inr (.inr y))
        _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (Sum.inr_injective.ne ne)
        (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hy))
        (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hz)) _ (mem_toRight.mp hl)))
  · intro S h
    by_cases r : S.toRight.Nonempty
    · obtain ⟨i, hi⟩ := r
      have m : Matching T S := fun x u hu v hv hx hy =>
        h (.inl x) u hu v hv (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hy)
      have := (charge pos m).2 _ (mem_toRight.mp hi) (by simp [T, pair_card])
      omega
    · rw [← card_toLeft_add_card_toRight, not_nonempty_iff_eq_empty.mp r, card_empty, add_zero]
      exact matchLeft S h

end ErdosSwarm.Erdos20.Pack
