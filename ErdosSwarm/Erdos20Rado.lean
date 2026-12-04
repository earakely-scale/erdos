import ErdosSwarm.Erdos20

/-!
# The Erdős–Rado sunflower lemma

`exists_sunflower_of_pow_mul_factorial_lt` is the classical bound of Erdős and Rado: a family of
more than `k ^ n * n!` sets of size `n` contains `k + 1` members whose pairwise intersections
are all equal. The proof is the textbook induction on `n` through a largest pairwise disjoint
subfamily. `f_le_pow_mul_factorial_add_one` transfers it to the Formal Conjectures threshold
`Erdos20.f`, which is the solved variant `Erdos20.erdos_20.variants.erdos_rado_bound`. Neither is
the open problem #20, which asks for a bound `c_k ^ n`.
-/

namespace ErdosSwarm.Erdos20

open Finset

/-- **Erdős–Rado.** A family of more than `k ^ n * n!` sets of size `n` contains `k + 1` members
with a common pairwise intersection `K`. -/
theorem exists_sunflower_of_pow_mul_factorial_lt {α : Type*} [DecidableEq α] (k n : ℕ)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = n)
    (hcard : k ^ n * n.factorial < F.card) :
    ∃ G ⊆ F, G.card = k + 1 ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  induction n generalizing F with
  | zero =>
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [mem_singleton, ← card_eq_zero]
      exact hF A hA
    have hle := card_le_card hsub
    simp only [pow_zero, Nat.factorial_zero, mul_one, card_singleton] at hcard hle
    omega
  | succ n ih =>
    classical
    -- A largest pairwise disjoint subfamily `D`.
    obtain ⟨D, hD, hmax⟩ := exists_max_image
      (F.powerset.filter fun D : Finset (Finset α) => (D : Set (Finset α)).PairwiseDisjoint id) card
      ⟨∅, by simp⟩
    rw [mem_filter, mem_powerset] at hD
    obtain ⟨hDF, hDdisj⟩ := hD
    by_cases hk : k + 1 ≤ D.card
    · -- `k + 1` disjoint members form a sunflower with empty kernel.
      obtain ⟨G, hGD, hG⟩ := exists_subset_card_eq hk
      refine ⟨G, hGD.trans hDF, hG, ∅, fun A hA B hB hne => ?_⟩
      exact disjoint_iff_inter_eq_empty.mp (hDdisj (hGD hA) (hGD hB) hne)
    · push Not at hk
      -- The union `U` of `D` is small and meets every member of `F`.
      have hUcard : (D.biUnion id).card ≤ k * (n + 1) :=
        calc (D.biUnion id).card ≤ ∑ A ∈ D, (id A).card := card_biUnion_le
          _ = ∑ A ∈ D, (n + 1) := sum_congr rfl fun A hA => hF A (hDF hA)
          _ = D.card * (n + 1) := by simp
          _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      have hmeet : ∀ A ∈ F, ∃ x ∈ D.biUnion id, x ∈ A := by
        intro A hA
        by_cases hAD : A ∈ D
        · have hne : A.Nonempty := by
            rw [← card_pos, hF A hA]
            omega
          obtain ⟨x, hx⟩ := hne
          exact ⟨x, mem_biUnion.mpr ⟨A, hAD, hx⟩, hx⟩
        · by_contra hcon
          push Not at hcon
          have hins : insert A D ∈
              F.powerset.filter fun D : Finset (Finset α) =>
                (D : Set (Finset α)).PairwiseDisjoint id := by
            rw [mem_filter, mem_powerset]
            refine ⟨insert_subset hA hDF, ?_⟩
            rw [coe_insert]
            refine hDdisj.insert fun B hB _ => ?_
            refine disjoint_left.mpr fun x hxA hxB => ?_
            exact hcon x (mem_biUnion.mpr ⟨B, hB, hxB⟩) hxA
          have hle := hmax _ hins
          rw [card_insert_of_notMem hAD] at hle
          omega
      -- Some point of `U` lies in many members of `F`.
      have hx : ∃ x, k ^ n * n.factorial < (F.filter fun A => x ∈ A).card := by
        by_contra hcon
        push Not at hcon
        have hcover : F ⊆ (D.biUnion id).biUnion fun x => F.filter fun A => x ∈ A := by
          intro A hA
          obtain ⟨x, hxU, hxA⟩ := hmeet A hA
          exact mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨hA, hxA⟩⟩
        have hle : F.card ≤ k ^ (n + 1) * (n + 1).factorial :=
          calc F.card ≤ ((D.biUnion id).biUnion fun x => F.filter fun A => x ∈ A).card :=
                card_le_card hcover
            _ ≤ ∑ x ∈ D.biUnion id, (F.filter fun A => x ∈ A).card := card_biUnion_le
            _ ≤ ∑ _x ∈ D.biUnion id, k ^ n * n.factorial := sum_le_sum fun x _ => hcon x
            _ = (D.biUnion id).card * (k ^ n * n.factorial) := by simp
            _ ≤ k * (n + 1) * (k ^ n * n.factorial) := Nat.mul_le_mul_right _ hUcard
            _ = k ^ (n + 1) * (n + 1).factorial := by
              rw [Nat.factorial_succ, pow_succ]
              ring
        omega
      obtain ⟨x, hx⟩ := hx
      -- Erase `x` from the members containing it and apply the induction hypothesis.
      have hmemx : ∀ A ∈ F.filter fun A => x ∈ A, x ∈ A := fun A hA => (mem_filter.mp hA).2
      have hinj : Set.InjOn (fun A : Finset α => A.erase x)
          ((F.filter fun A => x ∈ A : Finset (Finset α)) : Set (Finset α)) := by
        intro A hA B hB hAB
        have hAB' : A.erase x = B.erase x := hAB
        rw [← insert_erase (hmemx A hA), ← insert_erase (hmemx B hB), hAB']
      obtain ⟨G', hG'sub, hG'card, K', hK'⟩ :=
        ih ((F.filter fun A => x ∈ A).image fun A => A.erase x)
          (by
            intro B hB
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
            rw [card_erase_of_mem (hmemx A hA), hF A (mem_filter.mp hA).1]
            rfl)
          (by rwa [card_image_of_injOn hinj])
      have hG'x : ∀ B ∈ G', x ∉ B := by
        intro B hB
        obtain ⟨A, -, rfl⟩ := mem_image.mp (hG'sub hB)
        exact notMem_erase x A
      have hinj' : Set.InjOn (insert x) (G' : Set (Finset α)) := by
        intro A hA B hB hAB
        rw [← erase_insert (hG'x A hA), ← erase_insert (hG'x B hB), hAB]
      -- Put `x` back into the petals and the kernel.
      refine ⟨G'.image (insert x), ?_, ?_, insert x K', ?_⟩
      · intro B hB
        obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp (hG'sub hB')
        rw [insert_erase (hmemx A hA)]
        exact (mem_filter.mp hA).1
      · rw [card_image_of_injOn hinj', hG'card]
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
        rw [← insert_inter_distrib, hK' A' hA' B' hB' fun h => hne (by rw [h])]

/-- The Erdős–Rado bound for the Formal Conjectures threshold: `f n k ≤ (k - 1) ^ n * n! + 1`. -/
theorem f_le_pow_mul_factorial_add_one :
    type_of% @_root_.Erdos20.erdos_20.variants.erdos_rado_bound := by
  classical
  intro n k hn hk
  apply Nat.sInf_le
  intro α F ⟨hu, hF⟩
  obtain ⟨T, hcard, hmem⟩ :=
    exists_finset_family hn (Nat.lt_of_lt_of_le (Nat.succ_pos _) hF) hu
  have hTu (A : Finset α) (hA : A ∈ T) : A.card = n := by
    simpa only [Set.ncard_coe_finset] using hu _ ((hmem A).mp hA)
  obtain ⟨G, hGT, hG, K, hK⟩ :=
    exists_sunflower_of_pow_mul_factorial_lt (k - 1) n T hTu (by rw [hcard]; exact hF)
  refine ⟨((↑) : Finset α → Set α) '' (G : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (hmem A).mp (hGT hA)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hG]
    omega
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    rw [← Finset.coe_inter, hK A hA B hB (fun heq => hne (congrArg _ heq))]

end ErdosSwarm.Erdos20
