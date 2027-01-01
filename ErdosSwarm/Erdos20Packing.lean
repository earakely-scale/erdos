import ErdosSwarm.Erdos20Product

/-!
# Matching constraints and disjoint supports for sunflower lower bounds

Following Axante, Budala, Chitic, Dumitru and Nacu
(https://arxiv.org/abs/2609.06175, Lemma 3.3), add one point to all the
members on the second support. This side then costs only one matching
slot. The rank-zero case will start a recurrence at the first pair of tags.

Families are indexed injectively, so the members are distinct. Both
conditions range over finite sets of indices. Any selection of at most
one index satisfies both of them, also when its member is empty.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

namespace Pack

variable {I α : Type}

/-- A point in two distinct members belongs to every member of the selection. -/
def Flower (A : I → Finset α) (S : Finset I) : Prop :=
  ∀ x, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x ∈ A i → x ∈ A j → ∀ l ∈ S, x ∈ A l

/-- The selected members are pairwise disjoint. -/
def Matching (A : I → Finset α) (S : Finset I) : Prop :=
  ∀ x, ∀ i ∈ S, ∀ j ∈ S, x ∈ A i → x ∈ A j → i = j

end Pack

/-- A family of a distinct n-sets with no k-sunflower and matching number at most q. -/
def Pack (k q n a : ℕ) : Prop :=
  ∃ (α I : Type) (_ : Fintype I) (A : I → Finset α),
    Fintype.card I = a ∧ Function.Injective A ∧ (∀ i, (A i).card = n) ∧
    (∀ S, Pack.Flower A S → S.card < k) ∧ (∀ S, Pack.Matching A S → S.card ≤ q)

namespace Pack

variable {k q n a b s : ℕ}

/-- The rank-zero seed is the single empty set. It counts as a matching
of size one, which is why q ≥ 1 is needed. -/
theorem empty (hk : 2 ≤ k) (hq : 1 ≤ q) : Pack k q 0 1 := by
  refine ⟨Unit, Unit, inferInstance, fun _ => ∅, by simp, Function.injective_of_subsingleton _,
    fun _ => rfl, ?_, ?_⟩
  · intro S _
    have h := S.card_le_univ
    simp only [Fintype.card_unit] at h
    omega
  · intro S _
    simpa using S.card_le_univ.trans (show Fintype.card Unit ≤ q by simpa)

/-- At rank one take q distinct singletons. All q of them form both a
matching and a sunflower with empty kernel, which is why q < k is needed. -/
theorem singletons (hq : q < k) : Pack k q 1 q := by
  refine ⟨Fin q, Fin q, inferInstance, fun i => {i}, Fintype.card_fin _, ?_,
    fun _ => card_singleton _, ?_, ?_⟩
  · intro i j e
    simpa using e
  · intro S _
    exact lt_of_le_of_lt S.card_le_univ (by simpa)
  · intro S _
    simpa using S.card_le_univ

/-- Pass to the Formal Conjectures threshold at every positive rank. -/
theorem lt_f (h : Pack k q n a) (hn : 1 ≤ n) (hk : 2 ≤ k) : a < f n k := by
  classical
  obtain ⟨α, I, inst, A, rfl, inj, size, free, -⟩ := h
  let F : I → Set α := fun i => ↑(A i)
  have hi : Function.Injective F := Finset.coe_injective.comp inj
  apply (lt_f_iff_exists_sunflower_free hn hk).mpr
  refine ⟨α, Set.range F, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (Set.ncard_coe_finset _).trans (size i)
  · rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card]
  · rintro ⟨G, sub, hc, K, hK⟩
    obtain ⟨S, rfl⟩ := Set.subset_range_iff_exists_image_eq.mp sub
    obtain ⟨T, rfl⟩ := (Set.toFinite S).exists_finset_coe
    rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset] at hc
    apply hc.not_lt
    apply free
    intro x i hᵢ j hⱼ ne hx hy l hl
    by_cases e : i = l
    · exact e ▸ hx
    have mem (u) (hu : u ∈ T) : F u ∈ F '' (T : Set I) := Set.mem_image_of_mem _ hu
    have eq := (hK (mem i hᵢ) (mem j hⱼ) (hi.ne ne)).trans
      (hK (mem i hᵢ) (mem l hl) (hi.ne e)).symm
    have hz : x ∈ F i ∩ F l := eq ▸ (show x ∈ F i ∩ F j from ⟨hx, hy⟩)
    exact hz.2

/-- Combine a family with one spare matching slot and a star on a fresh support. -/
theorem star (hs : 2 ≤ s) (ha : Pack (s + 1) (s - 1) (n + 1) a) (hb : Pack (s + 1) s n b) :
    Pack (s + 1) s (n + 1) (a + b) := by
  obtain ⟨α, I, fi, A, rfl, ia, ua, fa, ma⟩ := ha
  obtain ⟨β, J, fj, B, rfl, ib, ub, fb, -⟩ := hb
  let C : I ⊕ J → Finset (α ⊕ Unit ⊕ β) := Sum.elim
    (fun i => (A i).disjSum ∅) (fun j => (∅ : Finset α).disjSum (disjSum {()} (B j)))
  have bound (S : Finset (I ⊕ J)) (m : Matching C S) : S.card ≤ s := by
    have hl : S.toLeft.card ≤ s - 1 := by
      apply ma
      intro x i hi j hj hx hy
      exact Sum.inl.inj (m (.inl x) _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
        (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hy))
    have hr : S.toRight.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact Sum.inr.inj (m (.inr (.inl ())) _ (mem_toRight.mp hi) _ (mem_toRight.mp hj)
        (by simp [C]) (by simp [C]))
    rw [← card_toLeft_add_card_toRight]
    omega
  refine ⟨_, _, inferInstance, C, Fintype.card_sum, ?_, ?_, ?_, bound⟩
  · rintro (i|i) (j|j) e
    · apply congrArg Sum.inl
      apply ia
      ext x
      simpa [C] using (show Sum.inl x ∈ C (.inl i) ↔ Sum.inl x ∈ C (.inl j) by rw [e])
    · have h : Sum.inr (Sum.inl ()) ∈ C (.inl i) := by rw [e]; simp [C]
      simp [C] at h
    · have h : Sum.inr (Sum.inl ()) ∈ C (.inl j) := by rw [← e]; simp [C]
      simp [C] at h
    · apply congrArg Sum.inr
      apply ib
      ext x
      simpa [C] using (show Sum.inr (Sum.inr x) ∈ C (.inr i) ↔
        Sum.inr (Sum.inr x) ∈ C (.inr j) by rw [e])
  · rintro (i|j) <;> simp [C, ua, ub, Nat.add_comm]
  · intro S h
    by_cases l : S.toLeft.Nonempty
    · by_cases r : S.toRight.Nonempty
      · obtain ⟨i, hi⟩ := l
        obtain ⟨j, hj⟩ := r
        apply Nat.lt_succ_of_le
        apply bound
        intro x u hu v hv hx hy
        by_contra ne
        have key := h x u hu v hv ne hx hy
        have p := key _ (mem_toLeft.mp hi)
        have q := key _ (mem_toRight.mp hj)
        cases x <;> simp [C] at p q
      · rw [← card_toLeft_add_card_toRight, not_nonempty_iff_eq_empty.mp r, card_empty, add_zero]
        apply fa
        intro x i hi j hj ne hx hy l hl
        exact inl_mem_disjSum.mp (h (.inl x) _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
          (Sum.inl_injective.ne ne) (inl_mem_disjSum.mpr hx)
          (inl_mem_disjSum.mpr hy) _ (mem_toLeft.mp hl))
    · rw [← card_toLeft_add_card_toRight, not_nonempty_iff_eq_empty.mp l, card_empty, zero_add]
      apply fb
      intro x i hi j hj ne hx hy l hl
      exact inr_mem_disjSum.mp (inr_mem_disjSum.mp (h (.inr (.inr x))
        _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (Sum.inr_injective.ne ne)
        (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hx))
        (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr hy)) _ (mem_toRight.mp hl)))

end Pack

end ErdosSwarm.Erdos20
