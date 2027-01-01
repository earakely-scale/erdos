import ErdosSwarm.Erdos20

/-!
# Strictly spread links

Choose a largest core K contained in more than C^(n - |K|) members.
Every nonempty extension that occurs in a member falls below or at
its own threshold. Removing K therefore gives strict spread, even
when the original family only exceeds C^n by one.
-/

namespace ErdosSwarm.Erdos20

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {K : Finset α}
  {n k C : ℕ}

/-- Every nonempty test set occurs in strictly less than the specified fraction. -/
def StrictSpread (C : ℕ) (T : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, S.Nonempty → C ^ S.card * #{A ∈ T | S ⊆ A} < T.card

/-- Remove a core from all members that contain it. -/
def coreLink (T : Finset (Finset α)) (K : Finset α) : Finset (Finset α) :=
  (T.filter fun A => K ⊆ A).image fun A => A \ K

/-- The finite sunflower condition in the finite formulation of problem 20. -/
def HasFlower (k : ℕ) (T : Finset (Finset α)) : Prop :=
  ∃ G ⊆ T, G.card = k ∧ ∃ R : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = R

theorem coreLink_card (T : Finset (Finset α)) (K : Finset α) :
    (coreLink T K).card = #{A ∈ T | K ⊆ A} := by
  exact card_image_of_injOn ((superset_injOn_sdiff K).mono fun _ h => (mem_filter.mp h).2)

theorem mem_coreLink_iff {A : Finset α} :
    A ∈ coreLink T K ↔ K ∪ A ∈ T ∧ Disjoint K A := by
  constructor
  · intro h
    obtain ⟨B, hB, rfl⟩ := mem_image.mp h
    obtain ⟨ht, hk⟩ := mem_filter.mp hB
    rw [union_sdiff_of_subset hk]
    exact ⟨ht, disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx⟩
  · rintro ⟨ht, hd⟩
    refine mem_image.mpr ⟨K ∪ A, mem_filter.mpr ⟨ht, subset_union_left⟩, ?_⟩
    exact union_sdiff_cancel_left hd

/-- Adjoining the core to each petal preserves its distinctness and all intersections. -/
theorem HasFlower.of_coreLink (h : HasFlower k (coreLink T K)) : HasFlower k T := by
  obtain ⟨G, sub, hc, R, hR⟩ := h
  have recover (A) (hA : A ∈ G) : (K ∪ A) \ K = A := by
    have hd := (mem_coreLink_iff.mp (sub hA)).2
    exact union_sdiff_cancel_left hd
  refine ⟨G.image (K ∪ ·), ?_, ?_, K ∪ R, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    exact (mem_coreLink_iff.mp (sub hB)).1
  · rw [← hc]
    apply card_image_of_injOn
    intro A hA B hB e
    exact (recover A hA).symm.trans ((congrArg (· \ K) e).trans (recover B hB))
  · intro A hA B hB ne
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hA
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hB
    rw [← union_inter_distrib_left, hR X hX Y hY (fun e => ne (by rw [e]))]

/-- A largest overrepresented core gives a positive-rank link with a bound
on the number of extensions of every nonempty test set. -/
theorem exists_strictSpread_coreLink
    (hu : ∀ A ∈ T, A.card = n) (hsize : C ^ n < T.card) :
    ∃ K : Finset α, K.card < n ∧ (∀ B ∈ coreLink T K, B.card = n - K.card) ∧
      C ^ (n - K.card) < (coreLink T K).card ∧ StrictSpread C (coreLink T K) ∧
      ∀ S : Finset α, S.Nonempty →
        C ^ S.card * #{B ∈ coreLink T K | S ⊆ B} ≤ C ^ (n - K.card) := by
  let P := (T.biUnion id).powerset.filter fun K =>
    C ^ (n - K.card) < #{A ∈ T | K ⊆ A}
  have hP : ∅ ∈ P := by simpa [P] using hsize
  obtain ⟨K, hk, hmax⟩ := exists_max_image P card ⟨∅, hP⟩
  have hlarge : C ^ (n - K.card) < (coreLink T K).card := by
    rw [coreLink_card]
    exact (mem_filter.mp hk).2
  have rank (B) (hB : B ∈ coreLink T K) : K.card + B.card = n := by
    obtain ⟨h, hd⟩ := mem_coreLink_iff.mp hB
    rw [← card_union_of_disjoint hd, hu _ h]
  have hlt : K.card < n := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, pow_zero] at hlarge
    apply hlarge.not_ge
    refine card_le_one.mpr fun A hA B hB => ?_
    have a := rank A hA
    have b := rank B hB
    rw [card_eq_zero.mp (show A.card = 0 by omega), card_eq_zero.mp (show B.card = 0 by omega)]
  have bound (S : Finset α) (hs : S.Nonempty) :
      C ^ S.card * #{B ∈ coreLink T K | S ⊆ B} ≤ C ^ (n - K.card) := by
    by_cases he : (coreLink T K).filter (fun B => S ⊆ B) = ∅
    · rw [he, card_empty, mul_zero]
      exact Nat.zero_le _
    obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hb, hsub⟩ := mem_filter.mp hB
    obtain ⟨ht, hd⟩ := mem_coreLink_iff.mp hb
    have hcard := card_union_of_disjoint (hd.mono_right hsub)
    have hspos := card_pos.mpr hs
    have fits : K.card + S.card ≤ n :=
      (Nat.add_le_add_left (card_le_card hsub) _).trans_eq (rank B hb)
    have small : #{A ∈ T | K ∪ S ⊆ A} ≤ C ^ (n - (K ∪ S).card) := by
      by_contra! big
      have hmem : K ∪ S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr
        ((union_subset subset_union_left (hsub.trans subset_union_right)).trans
          (subset_biUnion_of_mem id ht)), big⟩
      have := hmax _ hmem
      omega
    have hits : #{B ∈ coreLink T K | S ⊆ B} ≤ #{A ∈ T | K ∪ S ⊆ A} := by
      rw [coreLink, filter_image]
      apply card_image_le.trans
      apply card_le_card
      intro A hA
      obtain ⟨ha, hsa⟩ := mem_filter.mp hA
      obtain ⟨hat, hka⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hat, union_subset hka (hsa.trans sdiff_subset)⟩
    refine (Nat.mul_le_mul_left _ (hits.trans small)).trans_eq ?_
    rw [← pow_add, show S.card + (n - (K ∪ S).card) = n - K.card by omega]
  exact ⟨K, hlt, fun B hB => by have := rank B hB; omega, hlarge,
    fun S hs => (bound S hs).trans_lt hlarge, bound⟩

/-- Even trimming the link down to precisely one above the threshold works. -/
theorem exists_exact_strictSpread_link
    (hu : ∀ A ∈ T, A.card = n) (hsize : C ^ n < T.card) :
    ∃ K : Finset α, K.card < n ∧ ∃ U ⊆ coreLink T K, (∀ B ∈ U, B.card = n - K.card) ∧
      U.card = C ^ (n - K.card) + 1 ∧ StrictSpread C U := by
  obtain ⟨K, hk, rank, large, -, bound⟩ := exists_strictSpread_coreLink hu hsize
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq large
  refine ⟨K, hk, U, sub, fun B hB => rank B (sub hB), size, ?_⟩
  intro S hs
  rw [size]
  exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ (card_le_card
    (filter_subset_filter (fun B => S ⊆ B) sub))).trans (bound S hs))

end ErdosSwarm.Erdos20
