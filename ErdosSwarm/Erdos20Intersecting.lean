import ErdosSwarm.Erdos20LinkRecurrence

/-!
# Intersecting families and links for three-petal sunflowers

Two disjoint copies of an intersecting sunflower-free family still avoid
three-petal sunflowers. This halves the usual link bound when we count
members meeting a fixed member in exactly one prescribed point.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

/-- A uniform family without a three-petal sunflower. -/
structure FreeThree {α : Type} [DecidableEq α] (T : Finset (Finset α)) (n : ℕ) : Prop where
  size : ∀ A ∈ T, A.card = n
  avoid : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, A ≠ B → A ≠ C → B ≠ C →
    A ∩ B = A ∩ C → A ∩ B = B ∩ C → False

namespace FreeThree

variable {α : Type} [DecidableEq α] {T : Finset (Finset α)} {n : ℕ} {A B C : Finset α}

/-- Transfer the finite condition to the threshold from Formal Conjectures. -/
theorem card_le (h : FreeThree T n) (hn : 1 ≤ n) : T.card ≤ f n 3 - 1 := by
  suffices T.card < f n 3 by omega
  apply (lt_f_iff_exists_sunflower_free hn (by decide)).mpr
  refine ⟨α, ((↑) : Finset α → Set α) '' (T : Set _), ?_, ?_, ?_⟩
  · rintro _ ⟨A, ha, rfl⟩
    simpa only [Set.ncard_coe_finset] using h.size A ha
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  · rintro ⟨S, hs, hsize, K, hk⟩
    obtain ⟨P, Q, R, pq, pr, qr, rfl⟩ := Set.ncard_eq_three.mp hsize
    have hp : P ∈ ({P, Q, R} : Set _) := by simp
    have hq : Q ∈ ({P, Q, R} : Set _) := by simp
    have hr : R ∈ ({P, Q, R} : Set _) := by simp
    obtain ⟨A, ha, rfl⟩ := hs hp
    obtain ⟨B, hb, rfl⟩ := hs hq
    obtain ⟨C, hc, rfl⟩ := hs hr
    refine h.avoid A ha B hb C hc (fun e => pq (congrArg _ e)) (fun e => pr (congrArg _ e))
      (fun e => qr (congrArg _ e)) ?_ ?_ <;> apply Finset.coe_injective <;>
      simp only [Finset.coe_inter, hk hp hq pq, hk hp hr pr, hk hq hr qr]

private def tag (i : Bool) : α ↪ Bool × α := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

omit [DecidableEq α] in
private theorem tagged_meet (i j : Bool) (hab : ¬ Disjoint A B) :
    ¬ Disjoint (A.map (tag i)) (B.map (tag j)) ↔ i = j := by
  constructor
  · intro h
    obtain ⟨_, hu, hv⟩ := not_disjoint_iff.mp h
    obtain ⟨a, _, rfl⟩ := mem_map.mp hu
    obtain ⟨b, _, e⟩ := mem_map.mp hv
    exact congrArg Prod.fst e.symm
  · rintro rfl
    exact fun h => hab ((disjoint_map _).mp h)

/-- Tag two copies. In a sunflower, the three intersection tests agree.
At least two tags coincide, so all three must coincide. -/
theorem twice_card_le (h : FreeThree T n) (hn : 1 ≤ n)
    (hi : ∀ A ∈ T, ∀ B ∈ T, ¬ Disjoint A B) : 2 * T.card ≤ f n 3 - 1 := by
  let p : Bool × Finset α → Finset (Bool × α) := fun q => q.2.map (tag q.1)
  let D := univ (α := Bool) ×ˢ T
  have inj : Set.InjOn p (D : Set _) := by
    rintro ⟨i, A⟩ ha ⟨j, B⟩ hb e
    change A.map (tag i) = B.map (tag j) at e
    have ij : i = j := by
      apply (tagged_meet i j (hi A (mem_product.mp ha).2 B (mem_product.mp hb).2)).mp
      rw [e]
      exact fun d => hi B (mem_product.mp hb).2 B (mem_product.mp hb).2 ((disjoint_map _).mp d)
    subst j
    rw [map_inj.mp e]
  have free : FreeThree (D.image p) n := by
    constructor
    · intro P hp
      obtain ⟨⟨i, A⟩, ha, rfl⟩ := mem_image.mp hp
      exact (card_map _).trans (h.size A (mem_product.mp ha).2)
    · intro P hp Q hq R hr pq pr qr u v
      obtain ⟨⟨i, A⟩, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨⟨j, B⟩, hb, rfl⟩ := mem_image.mp hq
      obtain ⟨⟨k, C⟩, hc, rfl⟩ := mem_image.mp hr
      have a : A ∈ T := (mem_product.mp ha).2
      have b : B ∈ T := (mem_product.mp hb).2
      have c : C ∈ T := (mem_product.mp hc).2
      dsimp only [p] at u v
      have eq₁ := tagged_meet i j (hi A a B b)
      have eq₂ := tagged_meet i k (hi A a C c)
      have eq₃ := tagged_meet j k (hi B b C c)
      rw [disjoint_iff_inter_eq_empty] at eq₁ eq₂ eq₃
      rw [← u] at eq₂
      rw [← v] at eq₃
      have ij := eq₁.symm.trans eq₂
      have jk := eq₁.symm.trans eq₃
      have tags : ∀ a b c : Bool, (a = b ↔ a = c) → (a = b ↔ b = c) → a = b ∧ a = c := by decide
      have same := tags i j k ij jk
      obtain ⟨rfl, rfl⟩ := same
      rw [← map_inter, ← map_inter, map_inj] at u v
      exact h.avoid A a B b C c (by rintro rfl; exact pq rfl) (by rintro rfl; exact pr rfl)
        (by rintro rfl; exact qr rfl) u v
  have le := free.card_le hn
  rw [card_image_of_injOn inj, card_product, card_univ, Fintype.card_bool] at le
  exact le

private theorem link (h : FreeThree T (n + 1)) (x : α) (S : Finset (Finset α))
    (hs : S ⊆ T) (hx : ∀ B ∈ S, x ∈ B) :
    ∃ L : Finset (Finset α), L.card = S.card ∧ FreeThree L n ∧
      ∀ B ∈ L, insert x B ∈ S ∧ x ∉ B := by
  let L := S.image (fun A => A.erase x)
  have back : ∀ B ∈ L, insert x B ∈ S ∧ x ∉ B := by
    intro B hb
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    rw [insert_erase (hx A ha)]
    exact ⟨ha, notMem_erase x A⟩
  refine ⟨L, card_image_of_injOn ?_, ⟨?_, ?_⟩, back⟩
  · intro A ha B hb e
    change A.erase x = B.erase x at e
    rw [← insert_erase (hx A ha), ← insert_erase (hx B hb), e]
  · intro B hb
    have hc := h.size _ (hs (back B hb).1)
    rw [card_insert_of_notMem (back B hb).2] at hc
    exact Nat.succ.inj hc
  · have inj {P Q : Finset α} (hp : P ∈ L) (hq : Q ∈ L) (ne : P ≠ Q) :
        insert x P ≠ insert x Q := by
      intro e
      apply ne
      rw [← erase_insert (back P hp).2, ← erase_insert (back Q hq).2, e]
    intro A ha B hb C hc ab ac bc u v
    refine h.avoid _ (hs (back A ha).1) _ (hs (back B hb).1) _ (hs (back C hc).1)
      (inj ha hb ab) (inj ha hc ac) (inj hb hc bc) ?_ ?_
    · rw [← insert_inter_distrib, ← insert_inter_distrib, u]
    · rw [← insert_inter_distrib, ← insert_inter_distrib, v]

/-- The usual bound for the entire link of a point. -/
theorem degree_le (h : FreeThree T (n + 1)) (hn : 1 ≤ n) (x : α) :
    #{B ∈ T | x ∈ B} ≤ f n 3 - 1 := by
  obtain ⟨L, e, u, -⟩ := h.link x _ (filter_subset (fun B => x ∈ B) T)
    (fun _ hb => (mem_filter.mp hb).2)
  rw [← e]
  exact u.card_le hn

/-- When the trace on a member is a fixed singleton, two disjoint members
of the erased link would complete a sunflower with that member. -/
theorem twice_single_le (h : FreeThree T (n + 1)) (hn : 1 ≤ n) (ha : A ∈ T) (x : α) :
    2 * #{B ∈ T | A ∩ B = {x}} ≤ f n 3 - 1 := by
  let S := T.filter fun B => A ∩ B = {x}
  have sub : S ⊆ T := filter_subset _ _
  have hit : ∀ B ∈ S, x ∈ B := by
    intro B hb
    have e := (mem_filter.mp hb).2
    exact (mem_inter.mp (show x ∈ A ∩ B by rw [e]; simp)).2
  obtain ⟨L, e, u, back⟩ := h.link x S sub hit
  change 2 * S.card ≤ _
  rw [← e]
  apply u.twice_card_le hn
  intro P hp Q hq hd
  have ne {B : Finset α} (hb : B ∈ S) : A ≠ B := by
    rintro rfl
    have one : A ∩ A = {x} := (mem_filter.mp hb).2
    rw [inter_self] at one
    have c := h.size _ ha
    rw [one, card_singleton] at c
    omega
  have pq : insert x P ≠ insert x Q := by
    intro he
    have ep : P = Q := by rw [← erase_insert (back P hp).2, ← erase_insert (back Q hq).2, he]
    subst Q
    have size := u.size P hp
    rw [(show P = ∅ from disjoint_self.mp hd), card_empty] at size
    omega
  have p := (back P hp).1
  have q := (back Q hq).1
  refine h.avoid _ ha _ (sub p) _ (sub q) (ne p) (ne q) pq ?_ ?_
  · exact (mem_filter.mp p).2.trans (mem_filter.mp q).2.symm
  · rw [← insert_inter_distrib, disjoint_iff_inter_eq_empty.mp hd]
    exact (mem_filter.mp p).2

end FreeThree
end ErdosSwarm.Erdos20
