import ErdosSwarm.Erdos20Product
import ErdosSwarm.Erdos20RankTwo

/-!
# A link recurrence for the sunflower threshold

Take a sunflower-free family of `(n + 1)`-sets and a largest pairwise disjoint subfamily `D`.
`D` has at most `k - 1` members, and its union `U` meets every member. Erasing a point `x` from
the members through `x` gives a sunflower-free `n`-uniform link, so every point lies in at most
`f n k - 1` members. Counting incidences between `U` and the family, each member contributes at
least one and each member of `D` contributes `n + 1`. This gives
`f (n + 1) k - 1 ≤ (k - 1) * ((n + 1) * (f n k - 1) - n)`.

With the accepted value `f 2 3 = 7` it gives `f 3 3 ≤ 33` and `f 4 3 ≤ 251`.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

/-- **Counting step.** Suppose every member of `T` has `n + 1` points, every point lies in at
most `M` members, and every pairwise disjoint subfamily has at most `d` members. Then `T` has at
most `d * ((n + 1) * M - n)` members. -/
theorem card_le_of_degree_disjoint {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    {n d M : ℕ} (hu : ∀ A ∈ T, A.card = n + 1)
    (hdeg : ∀ x, #{A ∈ T | x ∈ A} ≤ M)
    (hdisj : ∀ D ⊆ T, (D : Set (Finset α)).PairwiseDisjoint id → D.card ≤ d) :
    T.card ≤ d * ((n + 1) * M - n) := by
  classical
  -- A largest pairwise disjoint subfamily `D`.
  obtain ⟨D, hD, hmax⟩ := exists_max_image
    (T.powerset.filter fun D : Finset (Finset α) => (D : Set (Finset α)).PairwiseDisjoint id) card
    ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hD
  obtain ⟨hDT, hDdisj⟩ := hD
  set U := D.biUnion id with hU
  have hUcard : U.card ≤ D.card * (n + 1) :=
    calc U.card ≤ ∑ A ∈ D, (id A).card := card_biUnion_le
      _ = ∑ A ∈ D, (n + 1) := sum_congr rfl fun A hA => hu A (hDT hA)
      _ = D.card * (n + 1) := by simp
  -- Every member meets `U`.
  have hmeet : ∀ A ∈ T, 1 ≤ (U ∩ A).card := by
    intro A hA
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← not_nonempty_iff_eq_empty, not_not]
    by_cases hAD : A ∈ D
    · have hne : A.Nonempty := by
        rw [← card_pos, hu A hA]
        omega
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨A, hAD, hx⟩, hx⟩⟩
    · by_contra hcon
      have hins : insert A D ∈
          T.powerset.filter fun D : Finset (Finset α) =>
            (D : Set (Finset α)).PairwiseDisjoint id := by
        rw [mem_filter, mem_powerset]
        refine ⟨insert_subset hA hDT, ?_⟩
        rw [coe_insert]
        refine hDdisj.insert fun B hB _ => ?_
        refine disjoint_left.mpr fun x hxA hxB => ?_
        exact hcon ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩⟩
      have hle := hmax _ hins
      rw [card_insert_of_notMem hAD] at hle
      omega
  -- Members of `D` lie inside `U`.
  have hinD : ∀ A ∈ D, (U ∩ A).card = n + 1 := by
    intro A hA
    have hAU : A ⊆ U := subset_biUnion_of_mem id hA
    rw [inter_eq_right.mpr hAU, hu A (hDT hA)]
  -- Lower bound on the incidences between `U` and `T`.
  have hlow : T.card + D.card * n ≤ ∑ A ∈ T, (U ∩ A).card := by
    calc T.card + D.card * n
        = ∑ A ∈ T, (1 + if A ∈ D then n else 0) := by
          rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hDT]
          simp
      _ ≤ ∑ A ∈ T, (U ∩ A).card := by
          apply sum_le_sum
          intro A hA
          by_cases hAD : A ∈ D
          · rw [if_pos hAD, hinD A hAD, add_comm]
          · rw [if_neg hAD]
            exact hmeet A hA
  -- Upper bound on the incidences from the degrees.
  have hup : ∑ A ∈ T, (U ∩ A).card ≤ U.card * M :=
    sum_card_inter_le fun x _ => hdeg x
  have hDd : D.card ≤ d := hdisj D hDT hDdisj
  have hmain : T.card + D.card * n ≤ D.card * ((n + 1) * M) :=
    calc T.card + D.card * n ≤ U.card * M := hlow.trans hup
      _ ≤ D.card * (n + 1) * M := Nat.mul_le_mul_right _ hUcard
      _ = D.card * ((n + 1) * M) := by ring
  rcases le_or_gt n ((n + 1) * M) with hnM | hnM
  · have hsplit : D.card * ((n + 1) * M) = D.card * ((n + 1) * M - n) + D.card * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hnM]
    have hmono : D.card * ((n + 1) * M - n) ≤ d * ((n + 1) * M - n) :=
      Nat.mul_le_mul_right _ hDd
    omega
  · have hM : M = 0 := by
      by_contra hM0
      have : n + 1 ≤ (n + 1) * M := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hM0)
      omega
    subst hM
    simp only [mul_zero] at hmain
    omega

/-- A finset family without a `k`-sunflower, written as in the Erdős–Rado theorem. -/
private def NoFinsetSunflower {α : Type*} [DecidableEq α] (T : Finset (Finset α)) (k : ℕ) :
    Prop :=
  ¬ ∃ G ⊆ T, G.card = k ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- **Link step.** In a sunflower-free `(n + 1)`-uniform family, each point lies in at most
`f n k - 1` members: erasing it gives a sunflower-free `n`-uniform family. -/
private theorem degree_le_pred_f {α : Type} [DecidableEq α] {T : Finset (Finset α)} {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hu : ∀ A ∈ T, A.card = n + 1) (hfree : NoFinsetSunflower T k)
    (x : α) : #{A ∈ T | x ∈ A} ≤ f n k - 1 := by
  classical
  set Tx := T.filter fun A => x ∈ A with hTx
  have hmemx : ∀ A ∈ Tx, x ∈ A := fun A hA => (mem_filter.mp hA).2
  have hinj : Set.InjOn (fun A : Finset α => A.erase x) (Tx : Set (Finset α)) := by
    intro A hA B hB hAB
    have hAB' : A.erase x = B.erase x := hAB
    rw [← insert_erase (hmemx A hA), ← insert_erase (hmemx B hB), hAB']
  set L := Tx.image fun A => A.erase x with hL
  have hLcard : L.card = Tx.card := card_image_of_injOn hinj
  have hLu : ∀ B ∈ L, B.card = n := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [card_erase_of_mem (hmemx A hA), hu A (mem_filter.mp hA).1]
    rfl
  have hLx : ∀ B ∈ L, x ∉ B := by
    intro B hB
    obtain ⟨A, -, rfl⟩ := mem_image.mp hB
    exact notMem_erase x A
  suffices hlt : Tx.card < f n k by omega
  apply (lt_f_iff_exists_sunflower_free hn hk).mpr
  have hSu : ∀ A ∈ ((↑) : Finset α → Set α) '' (L : Set (Finset α)), A.ncard = n := by
    rintro _ ⟨A, hA, rfl⟩
    rw [Set.ncard_coe_finset]
    exact hLu A hA
  refine ⟨α, _, hSu, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hLcard]
  · rintro ⟨S, hSL, hScard, K, hK⟩
    -- Pull the sunflower back to finsets and put `x` back into every petal.
    obtain ⟨G, hGcard, hGmem⟩ := exists_finset_family (by omega : 0 < n)
      (by omega : 0 < S.ncard) (fun A hA => hSu A (hSL hA))
    have hGL : G ⊆ L := by
      intro A hA
      obtain ⟨B, hB, heq⟩ := hSL ((hGmem A).mp hA)
      exact Finset.coe_injective heq ▸ hB
    have hinj' : Set.InjOn (insert x) (G : Set (Finset α)) := by
      intro A hA B hB hAB
      rw [← erase_insert (hLx A (hGL hA)), ← erase_insert (hLx B (hGL hB)), hAB]
    -- The kernel is the intersection of two distinct petals, hence a finset.
    obtain ⟨A₁, hA₁, A₂, hA₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
    have hKeq : K = ((A₁ ∩ A₂ : Finset α) : Set α) := by
      rw [Finset.coe_inter]
      exact (hK ((hGmem A₁).mp hA₁) ((hGmem A₂).mp hA₂) (Finset.coe_injective.ne h12)).symm
    apply hfree
    refine ⟨G.image (insert x), ?_, ?_, insert x (A₁ ∩ A₂), ?_⟩
    · intro B hB
      obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (hGL hB')
      rw [insert_erase (hmemx A hA)]
      exact (mem_filter.mp hA).1
    · rw [card_image_of_injOn hinj', hGcard, hScard]
    · intro A hA B hB hne
      obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
      obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
      have hne' : A' ≠ B' := fun h => hne (by rw [h])
      have hcore : A' ∩ B' = A₁ ∩ A₂ := by
        apply Finset.coe_injective
        rw [← hKeq, Finset.coe_inter]
        exact hK ((hGmem A').mp hA') ((hGmem B').mp hB') (Finset.coe_injective.ne hne')
      rw [← insert_inter_distrib, hcore]

/-- **Link recurrence.** For `1 ≤ n` and `2 ≤ k`,
`f (n + 1) k - 1 ≤ (k - 1) * ((n + 1) * (f n k - 1) - n)`. -/
theorem pred_f_succ_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    f (n + 1) k - 1 ≤ (k - 1) * ((n + 1) * (f n k - 1) - n) := by
  classical
  suffices h : f (n + 1) k ≤ (k - 1) * ((n + 1) * (f n k - 1) - n) + 1 by omega
  apply Nat.sInf_le
  intro α F ⟨hu, hF⟩
  obtain ⟨T, hTcard, hTmem⟩ := exists_finset_family (by omega : 0 < n + 1) (by omega) hu
  have hTu (A : Finset α) (hA : A ∈ T) : A.card = n + 1 := by
    simpa only [Set.ncard_coe_finset] using hu _ ((hTmem A).mp hA)
  by_contra hno
  -- `T` has no finset sunflower with `k` petals.
  have hfree : NoFinsetSunflower T k := by
    rintro ⟨G, hGT, hG, K, hK⟩
    apply hno
    refine ⟨((↑) : Finset α → Set α) '' (G : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact (hTmem A).mp (hGT hA)
    · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hG]
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      rw [← Finset.coe_inter, hK A hA B hB (fun heq => hne (congrArg _ heq))]
  -- At most `k - 1` members are pairwise disjoint.
  have hdisj : ∀ D ⊆ T, (D : Set (Finset α)).PairwiseDisjoint id → D.card ≤ k - 1 := by
    intro D hDT hDdisj
    by_contra hlarge
    obtain ⟨G, hGD, hG⟩ := exists_subset_card_eq (show k ≤ D.card by omega)
    refine hfree ⟨G, hGD.trans hDT, hG, ∅, fun A hA B hB hne => ?_⟩
    exact disjoint_iff_inter_eq_empty.mp (hDdisj (hGD hA) (hGD hB) hne)
  have hle := card_le_of_degree_disjoint hTu (degree_le_pred_f hn hk hTu hfree) hdisj
  omega

/-- With `f 2 3 = 7`, three-uniform families with `33` members contain a three-petal
sunflower. -/
theorem f_three_three_le : f 3 3 ≤ 33 := by
  have h : f 3 3 - 1 ≤ (3 - 1) * ((2 + 1) * (f 2 3 - 1) - 2) :=
    pred_f_succ_le (n := 2) (k := 3) (by decide) (by decide)
  rw [f_two_three] at h
  omega

/-- Iterating once more: `f 4 3 ≤ 251`. -/
theorem f_four_three_le : f 4 3 ≤ 251 := by
  have h : f 4 3 - 1 ≤ (3 - 1) * ((3 + 1) * (f 3 3 - 1) - 3) :=
    pred_f_succ_le (n := 3) (k := 3) (by decide) (by decide)
  have h3 := f_three_three_le
  omega

end ErdosSwarm.Erdos20
