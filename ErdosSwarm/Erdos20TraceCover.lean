import ErdosSwarm.Erdos20Spread

/-!
# Covering a family by traces on a maximum matching

Fix a member A. Sort its neighbors B by the missing subset S = A ∖ B.
Deleting the common trace A ∖ S gives a family of rank |S|. When S
is nonempty, it supplies an extra disjoint petal in the full link.
Thus even if the original matching bound is a + 1, the new one is a.
-/

namespace ErdosSwarm.Erdos20

open Finset

variable {α : Type*} [DecidableEq α] {T U : Finset (Finset α)}
  {A B S : Finset α} {a d n k : ℕ}

/-- An upper bound on the size of every matching. -/
def MatchingBound (T : Finset (Finset α)) (d : ℕ) : Prop :=
  ∀ D ⊆ T, (D : Set (Finset α)).PairwiseDisjoint id → D.card ≤ d

/-- Remove the common trace from one class of neighbors of A. -/
def missingLink (T : Finset (Finset α)) (A S : Finset α) :=
  coreLink (T.filter fun B => A \ B = S) (A \ S)

theorem HasFlower.mono (h : HasFlower k U) (hs : U ⊆ T) : HasFlower k T := by
  obtain ⟨G,hg,hc,hk⟩ := h
  exact ⟨G,hg.trans hs,hc,hk⟩

theorem matchingBound_of_no_flower (hf : ¬ HasFlower (d + 1) T) : MatchingBound T d := by
  intro D hd hm
  by_contra! big
  obtain ⟨G,hg,hc⟩ := exists_subset_card_eq big
  exact hf ⟨G,hg.trans hd,hc,∅,fun _ hp _ hq ne =>
    disjoint_iff_inter_eq_empty.mp (hm (hg hp) (hg hq) ne)⟩

theorem missingLink_card (T : Finset (Finset α)) (A S : Finset α) :
    (missingLink T A S).card = #{B ∈ T | A \ B = S} := by
  rw [missingLink, coreLink_card, filter_eq_self.mpr]
  intro B hb
  rw [← (mem_filter.mp hb).2]
  intro x hx
  by_contra he
  exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,he⟩)

theorem missingLink_subset (T : Finset (Finset α)) (A S : Finset α) :
    missingLink T A S ⊆ coreLink T (A \ S) := by
  intro P hp
  obtain ⟨h,hd⟩ := mem_coreLink_iff.mp hp
  exact mem_coreLink_iff.mpr ⟨(mem_filter.mp h).1,hd⟩

theorem no_flower_missingLink (hf : ¬ HasFlower k T) (A S : Finset α) :
    ¬ HasFlower k (missingLink T A S) :=
  fun h => hf (h.mono (missingLink_subset T A S)).of_coreLink

theorem missingLink_uniform (hu : ∀ B ∈ T, B.card = n) (ha : A ∈ T) (hs : S ⊆ A) :
    ∀ B ∈ missingLink T A S, B.card = S.card := by
  intro P hp
  obtain ⟨ht,hd⟩ := mem_coreLink_iff.mp (missingLink_subset T A S hp)
  have e := hu _ ht
  rw [card_union_of_disjoint hd,card_sdiff_of_subset hs,hu A ha] at e
  have := card_le_card hs
  rw [hu A ha] at this
  omega

theorem matchingBound_missingLink (hf : ¬ HasFlower (a + 2) T)
    (ha : A ∈ T) (hs : S ⊆ A) (hne : S.Nonempty) :
    MatchingBound (missingLink T A S) a := by
  intro D hd hm
  have miss (P) (hp : P ∈ D) : Disjoint S P := by
    have e := (mem_filter.mp (mem_coreLink_iff.mp (hd hp)).1).2
    apply disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ A \ ((A \ S) ∪ P) := by rwa [e]
    exact (mem_sdiff.mp hx').2 (mem_union_right _ hy)
  have fresh : S ∉ D := fun h => hne.ne_empty (disjoint_self.mp (miss _ h))
  have hsub : insert S D ⊆ coreLink T (A \ S) := by
    apply insert_subset _ (hd.trans (missingLink_subset T A S))
    exact mem_coreLink_iff.mpr ⟨by rwa [sdiff_union_of_subset hs],
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy⟩
  have mb : MatchingBound (coreLink T (A \ S)) (a + 1) :=
    matchingBound_of_no_flower fun h => hf h.of_coreLink
  have b := mb _ hsub (by
    rw [coe_insert]
    exact hm.insert fun P hp _ => miss P hp)
  rw [card_insert_of_notMem fresh] at b
  omega

private theorem neighborhood_le (ha : A.card = n) (w : ℕ → ℚ)
    (hw : ∀ S ⊂ A, ((missingLink T A S).card : ℚ) ≤ w S.card) :
    (#{B ∈ T | (A \ B).card < n} : ℚ) ≤ ∑ j ∈ range n, (n.choose j : ℚ) * w j := by
  have split : ∑ j ∈ range n, #{B ∈ T | (A \ B).card = j} =
      #{B ∈ T | (A \ B).card < n} := by
    simpa only [mem_range] using
      sum_card_fiberwise_eq_card_filter T (range n) (fun B => (A \ B).card)
  rw [← split, Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  have pieces : ∑ S ∈ A.powersetCard j, (missingLink T A S).card =
      #{B ∈ T | (A \ B).card = j} := by
    simp_rw [missingLink_card]
    simpa only [mem_powersetCard,sdiff_subset,true_and] using
      sum_card_fiberwise_eq_card_filter T (A.powersetCard j) (fun B => A \ B)
  rw [← pieces,Nat.cast_sum]
  calc
    _ ≤ ∑ _S ∈ A.powersetCard j, w j := by
      apply sum_le_sum
      intro S hs
      obtain ⟨sub,c⟩ := mem_powersetCard.mp hs
      have lt : S.card < A.card := by rw [c,ha]; exact mem_range.mp hj
      exact (hw S ⟨sub,fun e => lt.not_ge (card_le_card e)⟩).trans_eq (congrArg w c)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,ha]

/-- Each member meets some member of a largest matching. Sum over the
possible missing subsets of each matching member, grouped by size. -/
theorem trace_cover_le (hn : 0 < n) (hu : ∀ A ∈ T, A.card = n)
    (hm : MatchingBound T d) (w : ℕ → ℚ) (hpos : ∀ j, 0 ≤ w j)
    (hw : ∀ A ∈ T, ∀ S ⊂ A, ((missingLink T A S).card : ℚ) ≤ w S.card) :
    (T.card : ℚ) ≤ d * ∑ j ∈ range n, (n.choose j : ℚ) * w j := by
  classical
  obtain ⟨D,hD,hmax⟩ := exists_max_image
    (T.powerset.filter fun D : Finset (Finset α) => (D : Set (Finset α)).PairwiseDisjoint id)
    card ⟨∅, by simp⟩
  rw [mem_filter,mem_powerset] at hD
  let H := fun A : Finset α => T.filter fun B => (A \ B).card < n
  have cover : T ⊆ D.biUnion H := by
    intro B hb
    by_contra outside
    have miss (A) (ha : A ∈ D) : Disjoint B A := by
      apply disjoint_left.mpr
      intro x hx hy
      have s : A \ B ⊂ A := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hy)).2 hx⟩
      exact outside (mem_biUnion.mpr ⟨A,ha,mem_filter.mpr
        ⟨hb,(card_lt_card s).trans_eq (hu A (hD.1 ha))⟩⟩)
    have fresh : B ∉ D := by
      intro he
      have e := hu B hb
      rw [(show B = ∅ from disjoint_self.mp (miss B he)),card_empty] at e
      omega
    have h := hmax (insert B D) (by
      rw [mem_filter,mem_powerset,coe_insert]
      exact ⟨insert_subset hb hD.1,hD.2.insert fun A ha _ => miss A ha⟩)
    rw [card_insert_of_notMem fresh] at h
    omega
  let L := ∑ j ∈ range n, (n.choose j : ℚ) * w j
  have pos : 0 ≤ L := sum_nonneg fun j _ => mul_nonneg (by positivity) (hpos j)
  calc
    (T.card : ℚ) ≤ ↑(∑ A ∈ D, (H A).card) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ A ∈ D, ((H A).card : ℚ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _A ∈ D, L := sum_le_sum fun A ha =>
      neighborhood_le (hu A (hD.1 ha)) w (hw A (hD.1 ha))
    _ = D.card * L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ d * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hm D hD.1 hD.2) pos

end ErdosSwarm.Erdos20
