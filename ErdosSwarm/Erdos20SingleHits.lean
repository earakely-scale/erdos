import ErdosSwarm.Erdos20Intersecting

/-!
# A three-petal recurrence from single hits

Count the members meeting A with their intersection sizes, counting
single hits twice. At most two members suffice to meet every member.
For M(n) = f n 3 - 1 this replaces the leading factor 2(n+1) in the
link recurrence by 3(n+1)/2. This still gives a factorial upper bound.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

namespace FreeThree

variable {α : Type} [DecidableEq α] {T : Finset (Finset α)} {n : ℕ} {A B : Finset α}

/-- Members of T meeting A. -/
def hits (T : Finset (Finset α)) (A : Finset α) := T.filter fun B => ¬ Disjoint A B

/-- Charge each meeting member twice, with n−1 extra for A itself. -/
theorem hits_le (h : FreeThree T (n + 1)) (hn : 1 ≤ n) (ha : A ∈ T) :
    4 * (hits T A).card + 2 * (n - 1) ≤ 3 * (n + 1) * (f n 3 - 1) := by
  let H := hits T A
  let S := H.filter fun B => (A ∩ B).card = 1
  let L := fun x => T.filter fun B => A ∩ B = {x}
  have sub : S ⊆ A.biUnion L := by
    intro B hb
    obtain ⟨hm, e⟩ := mem_filter.mp hb
    obtain ⟨x, ex⟩ := card_eq_one.mp e
    have hx : x ∈ A ∩ B := by rw [ex]; simp
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨(mem_filter.mp hm).1, ex⟩⟩
  have single : 2 * S.card ≤ (n + 1) * (f n 3 - 1) := by
    calc 2 * S.card ≤ 2 * ∑ x ∈ A, (L x).card :=
          Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ x ∈ A, 2 * (L x).card := mul_sum _ _ _
      _ ≤ ∑ _x ∈ A, (f n 3 - 1) := sum_le_sum fun x _ => h.twice_single_le hn ha x
      _ = _ := by rw [sum_const, smul_eq_mul, h.size A ha]
  have total : ∑ B ∈ H, (A ∩ B).card ≤ (n + 1) * (f n 3 - 1) := by
    rw [← h.size A ha]
    exact sum_card_inter_le fun x _ =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h.degree_le hn x)
  have self : A ∈ H := by
    have hu := h.size A ha
    exact mem_filter.mpr ⟨ha, fun d => by rw [(show A = ∅ from disjoint_self.mp d), card_empty] at hu; omega⟩
  have low : 2 * H.card + (n - 1) ≤ (∑ B ∈ H, (A ∩ B).card) + S.card := by
    calc 2 * H.card + (n - 1) = ∑ B ∈ H, (2 + if B = A then n - 1 else 0) := by
          rw [sum_add_distrib, sum_ite_eq', if_pos self, sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ H, ((A ∩ B).card + if (A ∩ B).card = 1 then 1 else 0) := by
        apply sum_le_sum
        intro B hb
        by_cases e : B = A
        · subst B
          rw [inter_self, h.size A ha, if_pos rfl]
          omega
        · have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hb).2)
          rw [if_neg e]
          split <;> omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  change 4 * H.card + 2 * (n - 1) ≤ _
  rw [mul_assoc]
  omega

/-- One neighborhood covers an intersecting family. Otherwise any
disjoint pair has neighborhoods covering the entire family. -/
theorem family_le (h : FreeThree T (n + 1)) (hn : 1 ≤ n) (ht : T.Nonempty) :
    2 * T.card + 2 * (n - 1) ≤ 3 * (n + 1) * (f n 3 - 1) := by
  obtain ⟨A, ha⟩ := ht
  have a := h.hits_le hn ha
  by_cases hall : T ⊆ hits T A
  · have := card_le_card hall
    omega
  obtain ⟨B, hb, hmiss⟩ := not_subset.mp hall
  have ab : Disjoint A B := not_not.mp (fun d => hmiss (mem_filter.mpr ⟨hb, d⟩))
  have ne {P Q : Finset α} (hp : P ∈ T) (d : Disjoint P Q) : P ≠ Q := by
    rintro rfl
    have := h.size P hp
    rw [(show P = ∅ from disjoint_self.mp d), card_empty] at this
    omega
  have sub : T ⊆ hits T A ∪ hits T B := by
    intro C hc
    by_contra bad
    simp only [hits, mem_union, mem_filter, hc, true_and, not_or, not_not] at bad
    exact h.avoid _ ha _ hb _ hc (ne ha ab) (ne ha bad.1) (ne hb bad.2)
      (by rw [disjoint_iff_inter_eq_empty.mp ab, disjoint_iff_inter_eq_empty.mp bad.1])
      (by rw [disjoint_iff_inter_eq_empty.mp ab, disjoint_iff_inter_eq_empty.mp bad.2])
  have u := (card_le_card sub).trans (card_union_le _ _)
  have b := h.hits_le hn hb
  omega

end FreeThree

/-- The three-petal link recurrence with the single-hit saving. -/
theorem twice_pred_f_succ_three_le {n : ℕ} (hn : 1 ≤ n) :
    2 * (f (n + 1) 3 - 1) + 2 * (n - 1) ≤ 3 * (n + 1) * (f n 3 - 1) := by
  classical
  have positive : 1 < f (n + 1) 3 :=
    (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt
      (pow_lt_f (n := n + 1) (k := 2) (by omega) (by decide))
  obtain ⟨α, F, hu, hs, hf⟩ :=
    (lt_f_iff_exists_sunflower_free (n := n + 1) (k := 3) (by omega) (by decide)).mp
      (Nat.sub_lt (by omega : 0 < f (n + 1) 3) Nat.zero_lt_one)
  obtain ⟨T, ht, hm⟩ := exists_finset_family (by omega : 0 < n + 1) (by omega) hu
  have free : FreeThree T (n + 1) := by
    constructor
    · intro A ha
      simpa only [Set.ncard_coe_finset] using hu _ ((hm A).mp ha)
    · intro A ha B hb C hc ab ac bc u v
      let G : Finset (Finset α) := {A, B, C}
      have sub : G ⊆ T := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
      have eq : ∀ P ∈ G, ∀ Q ∈ G, P ≠ Q → P ∩ Q = A ∩ B := by
        intro P hp Q hq pq
        simp only [G, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          first | exact (pq rfl).elim | rfl | exact u.symm | exact v.symm |
            exact inter_comm _ _ | exact (inter_comm _ _).trans u.symm |
            exact (inter_comm _ _).trans v.symm
      apply hf
      refine ⟨((↑) : Finset α → Set α) '' (G : Set _), ?_, ?_, (↑(A ∩ B) : Set α), ?_⟩
      · rintro _ ⟨P, hp, rfl⟩
        exact (hm P).mp (sub hp)
      · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
        simp [G, ab, ac, bc]
      · rintro _ ⟨P, hp, rfl⟩ _ ⟨Q, hq, rfl⟩ ne
        rw [← Finset.coe_inter, eq P hp Q hq (fun he => ne (congrArg _ he))]
  have := free.family_le hn (card_pos.mp (by omega))
  omega

theorem f_three_three_le_27 : f 3 3 ≤ 27 := by
  have h := twice_pred_f_succ_three_le (n := 2) (by decide)
  rw [f_two_three, show 2 + 1 = (3 : ℕ) by rfl] at h
  omega

theorem f_four_three_le_of_single_hits : f 4 3 ≤ 155 := by
  have h := twice_pred_f_succ_three_le (n := 3) (by decide)
  rw [show 3 + 1 = (4 : ℕ) by rfl] at h
  have := f_three_three_le_27
  omega

theorem f_four_three_le_119_of_le_21 (h3 : f 3 3 ≤ 21) : f 4 3 ≤ 119 := by
  have h := twice_pred_f_succ_three_le (n := 3) (by decide)
  rw [show 3 + 1 = (4 : ℕ) by rfl] at h
  omega

end ErdosSwarm.Erdos20
