import ErdosSwarm.Erdos20Packing
import ErdosSwarm.Erdos20FourPetal

/-!
# Tetrahedron faces for four petals

Vary the singleton and pair construction of Axante, Budala, Chitic,
Dumitru and Nacu (https://arxiv.org/abs/2609.06175, §3). Use three
singleton tags and all four faces of a tetrahedron. Two faces share
at least two points, so a mixed sunflower uses at most one face.
A matching containing a face can use at most one singleton.
-/

namespace ErdosSwarm.Erdos20.Pack

open Finset

/-- The five-vertex component of `tenEdges`. -/
private def edges : Fin 7 → Finset (Fin 5) :=
  ![{0,2}, {0,3}, {0,4}, {1,3}, {1,4}, {2,3}, {2,4}]

/-- Seven edges of maximum degree three on five vertices. -/
theorem seven : Pack 4 2 2 7 := by
  have size : ∀ i, (edges i).card = 2 := by decide +kernel
  have bound (S : Finset (Fin 7)) (h : Matching edges S) : S.card ≤ 2 := by
    have dis : (S : Set (Fin 7)).PairwiseDisjoint edges := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun x hx hy => ne (h x i hi j hj hx hy)
    have c := (S.biUnion edges).card_le_univ
    rw [card_biUnion dis] at c
    simp only [size, sum_const, smul_eq_mul, Fintype.card_fin] at c
    omega
  refine ⟨_, _, inferInstance, edges, Fintype.card_fin _, ?_, size, ?_, bound⟩
  · intro i j
    exact (show ∀ i j, edges i = edges j → i = j by decide +kernel) _ _
  · intro S h
    by_cases m : Matching edges S
    · have := bound S m
      omega
    unfold Matching at m
    push Not at m
    obtain ⟨x,i,hi,j,hj,hx,hy,ne⟩ := m
    have deg : ∀ x, (univ.filter fun i => x ∈ edges i).card < 4 := by decide +kernel
    exact lt_of_le_of_lt (card_le_card fun l hl => mem_filter.mpr
      ⟨mem_univ l, h x i hi j hj ne hx hy l hl⟩) (deg x)

private def face (i : Fin 4) := univ.erase i

private theorem face_card (i : Fin 4) : (face i).card = 3 := by
  simp [face]

private theorem overlap : ∀ i j, 2 ≤ (face i ∩ face j).card := by decide +kernel

/-- Three faces forming a sunflower, allowing repeated labels, coincide. -/
private theorem rigid : ∀ i j k,
    face i ∩ face j ⊆ face k → face j ∩ face k ⊆ face i →
    face i ∩ face k ⊆ face j → i = j := by decide +kernel

/-- A matching projects injectively to the nonempty tails. -/
private theorem project_match {I P α : Type} {A : I → Finset α} {S : Finset (P × I)}
    (pos : ∀ i, (A i).Nonempty) (ma : ∀ U, Matching A U → U.card ≤ 2)
    (m : Matching (fun p : P × I => A p.2) S) : S.card ≤ 2 := by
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
    (fa : ∀ U, Flower A U → U.card < 4)
    (same : ∀ i ∈ S, ∀ j ∈ S, i.1 = j.1)
    (h : Flower (fun p : P × I => A p.2) S) : S.card < 4 := by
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

/-- Singletons on three vertices and all four faces, including when
the second family consists of the empty set. -/
theorem faceTags {a c n : ℕ} (ha : Pack 4 2 (n + 2) a) (hc : Pack 4 3 n c) :
    Pack 4 2 (n + 3) (3 * a + 4 * c) := by
  classical
  obtain ⟨α, I, fi, A, rfl, ia, ua, fa, ma⟩ := ha
  obtain ⟨β, J, fj, B, rfl, ib, ub, fb, -⟩ := hc
  let L := Fin 3 × I
  let R := Fin 4 × J
  let T : L ⊕ R → Finset (Fin 4) :=
    Sum.elim (fun i => {i.1.castSucc}) (fun j => face j.1)
  let D : L ⊕ R → Finset (α ⊕ β) := Sum.elim
    (fun i => (A i.2).disjSum ∅) (fun j => disjSum ∅ (B j.2))
  let C := fun i => (T i).disjSum (D i)
  have tail (i) : (A i).Nonempty := card_pos.mp (by rw [ua]; omega)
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
    · simp [T, face_card] at u
    · simp [T, face_card] at u
    · have eq : i.1 = j.1 := by
        have h : i.1 ∉ face j.1 := (show face i.1 = face j.1 from t) ▸ notMem_erase _ _
        simpa [face] using h
      refine congrArg Sum.inr (Prod.ext eq (ib ?_))
      ext y
      simpa [D] using (show Sum.inr y ∈ D (.inr i) ↔ Sum.inr y ∈ D (.inr j) by rw [d])
  · rintro (i|j) <;> simp [C, D, T, face_card, ua, ub] <;> omega
  · intro S h
    have sub (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) (k) (hk : k ∈ S) :
        T i ∩ T j ⊆ T k := by
      intro x hx
      obtain ⟨xi,xj⟩ := mem_inter.mp hx
      exact inl_mem_disjSum.mp (h (.inl x) i hi j hj ne
        (inl_mem_disjSum.mpr xi) (inl_mem_disjSum.mpr xj) k hk)
    rw [← card_toLeft_add_card_toRight]
    by_contra! big
    by_cases l : S.toLeft.Nonempty
    · by_cases r : S.toRight.Nonempty
      · obtain ⟨u, hu⟩ := l
        obtain ⟨v, hv⟩ := r
        have small : S.toRight.card ≤ 1 := by
          apply card_le_one.mpr
          intro i hi j hj
          by_contra ne
          have b := (overlap i.1 j.1).trans (card_le_card
            (sub _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (Sum.inr_injective.ne ne)
              _ (mem_toLeft.mp hu)))
          simp [T] at b
        have le : S.toLeft.card ≤ 2 := by
          refine project_match tail ma ?_
          intro y i hi j hj hy hz
          by_contra ne
          have := h (.inr (.inl y)) _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
            (Sum.inl_injective.ne ne) (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy))
            (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hz)) _ (mem_toRight.mp hv)
          simp [C, D] at this
        omega
      · rw [not_nonempty_iff_eq_empty.mp r, card_empty, add_zero] at big
        have dup : ¬ Set.InjOn Prod.fst (S.toLeft : Set L) := by
          intro inj
          have b := (S.toLeft.image Prod.fst).card_le_univ
          rw [card_image_of_injOn inj, Fintype.card_fin] at b
          omega
        unfold Set.InjOn at dup
        push Not at dup
        obtain ⟨i,hi,j,hj,eq,ne⟩ := dup
        have same (k) (hk : k ∈ S.toLeft) : i.1 = k.1 := by
          have b := sub _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
            (Sum.inl_injective.ne ne) _ (mem_toLeft.mp hk)
          simpa [T, eq] using b
        apply big.not_gt
        refine project_flower fa (fun u hu v hv => (same u hu).symm.trans (same v hv)) ?_
        intro y u hu v hv neq hy hz w hw
        exact inl_mem_disjSum.mp (inr_mem_disjSum.mp (h (.inr (.inl y))
          _ (mem_toLeft.mp hu) _ (mem_toLeft.mp hv) (Sum.inl_injective.ne neq)
          (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy))
          (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hz)) _ (mem_toLeft.mp hw)))
    · rw [not_nonempty_iff_eq_empty.mp l, card_empty, zero_add] at big
      have same (i) (hi : i ∈ S.toRight) (j) (hj : j ∈ S.toRight) : i.1 = j.1 := by
        by_cases ne : i = j
        · rw [ne]
        have ex : ∃ k ∈ S.toRight, k ∉ ({i,j} : Finset R) := by
          by_contra! bad
          have c := card_le_card (show S.toRight ⊆ {i,j} from bad)
          rw [card_pair ne] at c
          omega
        obtain ⟨k,hk,nk⟩ := ex
        simp only [mem_insert,mem_singleton,not_or] at nk
        have lift (u) (hu : u ∈ S.toRight) (v) (hv : v ∈ S.toRight)
            (w) (hw : w ∈ S.toRight) (neq : u ≠ v) : face u.1 ∩ face v.1 ⊆ face w.1 :=
          sub _ (mem_toRight.mp hu) _ (mem_toRight.mp hv)
            (Sum.inr_injective.ne neq) _ (mem_toRight.mp hw)
        exact rigid _ _ _ (lift i hi j hj k hk ne) (lift j hj k hk i hi (Ne.symm nk.2))
          (lift i hi k hk j hj (Ne.symm nk.1))
      apply big.not_gt
      refine project_flower fb same ?_
      intro y i hi j hj ne hy hz l hl
      exact inr_mem_disjSum.mp (inr_mem_disjSum.mp (h (.inr (.inr y))
        _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (Sum.inr_injective.ne ne)
        (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hy))
        (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hz)) _ (mem_toRight.mp hl)))
  · intro S h
    by_cases r : S.toRight.Nonempty
    · obtain ⟨i, hi⟩ := r
      have dis : (S : Set (L ⊕ R)).PairwiseDisjoint T := by
        intro u hu v hv ne
        exact disjoint_left.mpr fun x hx hy => ne (h (.inl x) u hu v hv
          (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hy))
      have b := (S.biUnion T).card_le_univ
      rw [card_biUnion dis, Fintype.card_fin] at b
      have l : ∑ _u ∈ S, 1 = S.card := by simp
      have m : ∑ u ∈ S, (1 + if u = Sum.inr i then 2 else 0) ≤ ∑ u ∈ S, (T u).card := by
        apply sum_le_sum
        rintro (u|v) _
        · simp [T]
        · simp [T, face_card]
          split <;> decide
      rw [sum_add_distrib, l, sum_ite_eq', if_pos (mem_toRight.mp hi)] at m
      omega
    · rw [← card_toLeft_add_card_toRight, not_nonempty_iff_eq_empty.mp r, card_empty, add_zero]
      refine project_match tail ma ?_
      intro x i hi j hj hx hy
      exact Sum.inl.inj (h (.inr (.inl x)) _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
        (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hx))
        (inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hy)))

end ErdosSwarm.Erdos20.Pack
