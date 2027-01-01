import ErdosSwarm.Erdos20Amplification
import ErdosSwarm.Erdos20Spread

/-!
# A fixed-base reduction of the sunflower bound

A nonempty strictly spread family of positive rank exceeds the
exponential threshold by testing spread on any member. Conversely a
counterexample to the threshold yields a strictly spread counterexample,
even one with exactly one more member than the corresponding power.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

variable {C n k : ℕ}

/-- The spread test has no size assumption. -/
def SpreadFlowerBound (k C : ℕ) : Prop :=
  ∀ n ≥ 1, ∀ (α : Type) [DecidableEq α] (T : Finset (Finset α)),
    (∀ A ∈ T, A.card = n) → T.Nonempty → StrictSpread C T → HasFlower k T

theorem StrictSpread.pow_lt_card {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    (hs : StrictSpread C T) (hn : 1 ≤ n) (hu : ∀ A ∈ T, A.card = n) (ht : T.Nonempty) :
    C ^ n < T.card := by
  obtain ⟨A, hA⟩ := ht
  have h := hs A (card_pos.mp (by rw [hu A hA]; exact hn))
  rw [hu A hA] at h
  exact (Nat.le_mul_of_pos_right _ (card_pos.mpr
    ⟨A, mem_filter.mpr ⟨hA, Subset.rfl⟩⟩)).trans_lt h

private theorem flower_of_threshold {α : Type} [DecidableEq α] {T : Finset (Finset α)}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hu : ∀ A ∈ T, A.card = n)
    (h : f n k ≤ T.card) : HasFlower k T := by
  classical
  let F := ((↑) : Finset α → Set α) '' (T : Set _)
  have hF : ∀ A ∈ F, A.ncard = n := by
    rintro _ ⟨A, hA, rfl⟩
    exact (Set.ncard_coe_finset A).trans (hu A hA)
  have hc : T.card ≤ F.ncard := by
    unfold F
    rw [Set.ncard_image_of_injective _ Finset.coe_injective,
      Set.ncard_coe_finset]
  have ex : ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
    by_contra hno
    exact h.not_gt ((lt_f_iff_exists_sunflower_free hn hk).mpr ⟨α, F, hF, hc, hno⟩)
  obtain ⟨S, hS, hs, R, hR⟩ := ex
  obtain ⟨G, size, mem⟩ := exists_finset_family hn (by omega : 0 < S.ncard)
    (fun A hA => hF A (hS hA))
  have cardG := size.trans hs
  obtain ⟨A, hA, B, hB, ne⟩ := one_lt_card.mp (by omega : 1 < G.card)
  refine ⟨G, ?_, cardG, A ∩ B, ?_⟩
  · intro X hX
    obtain ⟨Y, hY, eq⟩ := hS ((mem X).mp hX)
    exact Finset.coe_injective eq ▸ hY
  · intro X hX Y hY hne
    apply Finset.coe_injective
    rw [coe_inter, coe_inter]
    exact (hR ((mem X).mp hX) ((mem Y).mp hY) (Finset.coe_injective.ne hne)).trans
      (hR ((mem A).mp hA) ((mem B).mp hB) (Finset.coe_injective.ne ne)).symm

/-- It suffices to check strictly spread families of exactly the first size
above the bound. The rank of the link can be smaller than the original rank. -/
theorem f_le_of_exact_spread
    (hex : ∀ d ≥ 1, ∀ (α : Type) [DecidableEq α] (U : Finset (Finset α)),
      (∀ B ∈ U, B.card = d) → U.card = C ^ d + 1 → StrictSpread C U → HasFlower k U)
    (hn : 1 ≤ n) : f n k ≤ C ^ n + 1 := by
  classical
  apply Nat.sInf_le
  intro α F ⟨hu, hc⟩
  obtain ⟨T, hT, mem⟩ := exists_finset_family hn (by omega : 0 < F.ncard) hu
  have rank (A) (hA : A ∈ T) : A.card = n := by
    simpa only [Set.ncard_coe_finset] using hu _ ((mem A).mp hA)
  obtain ⟨K, hk, U, sub, rankU, size, spread⟩ :=
    exists_exact_strictSpread_link rank (by omega : C ^ n < T.card)
  obtain ⟨G, hG, hsize, R, hR⟩ := hex _ (by omega) α U rankU size spread
  have hl : HasFlower k (coreLink T K) := ⟨G, hG.trans sub, hsize, R, hR⟩
  obtain ⟨D, hD, hd, Q, hQ⟩ := hl.of_coreLink
  refine ⟨((↑) : Finset α → Set α) '' (D : Set _), ?_, ?_, (Q : Set α), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (mem A).mp (hD hA)
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hd]
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ ne
    rw [← coe_inter, hQ A hA B hB (fun e => ne (by rw [e]))]

theorem f_le_pow_add_one_iff_spread (hk : 2 ≤ k) :
    (∀ n ≥ 1, f n k ≤ C ^ n + 1) ↔ SpreadFlowerBound k C := by
  constructor
  · intro h n hn α _ T hu ht hs
    exact flower_of_threshold hk hn hu ((h n hn).trans (hs.pow_lt_card hn hu ht))
  · intro h n hn
    apply f_le_of_exact_spread _ hn
    intro d hd α _ U rank size spread
    exact h d hd α U rank (card_pos.mp (by omega)) spread

theorem erdos_20_iff_spread :
    (type_of% @_root_.Erdos20.erdos_20) ↔
      ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ SpreadFlowerBound k C := by
  rw [erdos_20_iff_frequently_f_le_pow_add_one]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  apply exists_congr
  intro C
  exact and_congr_right fun hC =>
    (frequently_f_le_pow_add_one_iff hk hC).trans (f_le_pow_add_one_iff_spread hk)

/-- A matching in each spread family would suffice by using the empty kernel. -/
theorem erdos_20_of_spread_matching
    (h : ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ ∀ n ≥ 1, ∀ (α : Type) [DecidableEq α]
      (T : Finset (Finset α)), (∀ A ∈ T, A.card = n) → T.Nonempty → StrictSpread C T →
        ∃ D ⊆ T, D.card = k ∧ (D : Set (Finset α)).PairwiseDisjoint id) :
    type_of% @_root_.Erdos20.erdos_20 := by
  apply erdos_20_iff_spread.mpr
  intro k hk
  obtain ⟨C, hC, hm⟩ := h k hk
  refine ⟨C, hC, ?_⟩
  intro n hn α _ T hu ht hs
  obtain ⟨D, sub, size, disj⟩ := hm n hn α T hu ht hs
  exact ⟨D, sub, size, ∅, fun _ ha _ hb ne =>
    disjoint_iff_inter_eq_empty.mp (disj ha hb ne)⟩

end ErdosSwarm.Erdos20
