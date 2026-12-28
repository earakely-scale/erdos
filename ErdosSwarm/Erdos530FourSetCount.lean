import ErdosSwarm.Erdos530LabelClass
import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdős #530 in Lean P9em: bounded edge loads force `|U| = O(√M)`

`U` is a set of integers in `[1, M]` and `G` a graph on `ℤ`.

**Lean-checked here:**
* `four_set_count`: `U` contains at least about `|U|⁴ / (16 M)` additive four-sets.
* `card_le_of_bounded_loads`: if at most `Q` of them have no edge of `G`, degrees inside `U` are at
  most `Δ`, and each edge lies in at most `T` of them, then
  `(|U| (|U| - 1))² ≤ 16 M Q + 8 M |U| Δ T + 6 M |U| (|U| - 1)`.

**Proof.** By Cauchy-Schwarz many pairs of pairs `x < y` in `U` have the same difference. Such a
pair of pairs is trivial, a 3-term progression, or a four-set, and each four-set arises from at most
four ordered pairs of pairs. A four-set with an edge is counted at both orientations of that edge.

**Not Lean-checked here:** the link to final leaves, which is on paper. No bound for Sidon subsets
changes.
-/
namespace ErdosSwarm.Erdos530HPerfect
open Finset
variable {G : SimpleGraph ℤ} {U : Finset ℤ} {M Q Δ T : ℕ}

/-- The pairs `x < y` in `U`. -/
private def pairs (U : Finset ℤ) : Finset (ℤ × ℤ) := {p ∈ U ×ˢ U | p.1 < p.2}

private lemma mem_pairs {p : ℤ × ℤ} : p ∈ pairs U ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 := by
  simp [pairs]

private lemma two_mul_card_pairs (U : Finset ℤ) : 2 * #(pairs U) = #U * (#U - 1) := by
  have h1 : #{p ∈ U.offDiag | p.1 < p.2} + #{p ∈ U.offDiag | ¬ p.1 < p.2} = #U.offDiag :=
    card_filter_add_card_filter_not _
  have h2 : #{p ∈ U.offDiag | p.1 < p.2} = #(pairs U) := by
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag, mem_pairs]
    constructor
    · rintro ⟨⟨a, b, -⟩, c⟩; exact ⟨⟨a, b⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, b, c.ne⟩, c⟩
  have h3 : #{p ∈ U.offDiag | ¬ p.1 < p.2} = #(pairs U) := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      rw [mem_coe, mem_filter, mem_offDiag] at hp
      rw [mem_coe, mem_pairs]
      exact ⟨⟨hp.1.2.1, hp.1.1⟩, lt_of_le_of_ne (not_lt.1 hp.2) (Ne.symm hp.1.2.2)⟩
    · intro p hp
      rw [mem_coe, mem_pairs] at hp
      rw [mem_coe, mem_filter, mem_offDiag]
      exact ⟨⟨hp.1.2, hp.1.1, hp.2.ne'⟩, not_lt.2 hp.2.le⟩
  rw [offDiag_card] at h1
  rw [Nat.mul_sub_one]
  omega

/-- Pairs of pairs with the same difference. -/
private def coll (U : Finset ℤ) : Finset ((ℤ × ℤ) × ℤ × ℤ) :=
  {k ∈ pairs U ×ˢ pairs U | k.1.2 - k.1.1 = k.2.2 - k.2.1}

private lemma mem_coll {k : (ℤ × ℤ) × ℤ × ℤ} : k ∈ coll U ↔
    (k.1 ∈ pairs U ∧ k.2 ∈ pairs U) ∧ k.1.2 - k.1.1 = k.2.2 - k.2.1 := by
  simp [coll]

private lemma sq_card_pairs_le (hU : U ⊆ Icc 1 (M : ℤ)) :
    #(pairs U) ^ 2 ≤ M * #(coll U) := by
  have hm : ∀ p ∈ pairs U, p.2 - p.1 ∈ Icc 1 (M : ℤ) := by
    intro p hp
    rw [mem_pairs] at hp
    have h1 := mem_Icc.1 (hU hp.1.1)
    have h2 := mem_Icc.1 (hU hp.1.2)
    rw [mem_Icc]
    omega
  have e1 := card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.2 - p.1)
    (s := pairs U) (t := Icc 1 (M : ℤ)) hm
  have e2 := card_eq_sum_card_fiberwise (f := fun k : (ℤ × ℤ) × ℤ × ℤ => k.1.2 - k.1.1)
    (s := coll U) (t := Icc 1 (M : ℤ)) fun k hk => hm _ (mem_coll.1 hk).1.1
  have e3 : ∀ d ∈ Icc 1 (M : ℤ), #{k ∈ coll U | k.1.2 - k.1.1 = d} =
      #{p ∈ pairs U | p.2 - p.1 = d} ^ 2 := by
    intro d _
    rw [sq, ← card_product]
    congr 1
    ext k
    simp only [mem_filter, mem_product, mem_coll]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩; exact ⟨⟨a, e⟩, b, c ▸ e⟩
    · rintro ⟨⟨a, e⟩, b, c⟩; exact ⟨⟨⟨a, b⟩, e.trans c.symm⟩, e⟩
  have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 (M : ℤ))
    (f := fun d => #{p ∈ pairs U | p.2 - p.1 = d})
  rw [← e1, ← sum_congr rfl e3, ← e2, Int.card_Icc] at h
  simpa using h

/-- Sorted quadruples are compared entry by entry. -/
private lemma sorted_le {a b c d a' b' c' d' : ℤ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h1' : a' < b') (h2' : b' < c') (h3' : c' < d')
    (h : ({a, b, c, d} : Finset ℤ) ⊆ {a', b', c', d'}) : a' ≤ a ∧ b' ≤ b ∧ c' ≤ c ∧ d' ≤ d := by
  have ha := h (show a ∈ _ by simp)
  have hb := h (show b ∈ _ by simp)
  have hc := h (show c ∈ _ by simp)
  have hd := h (show d ∈ _ by simp)
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  have a1 : a' ≤ a := by omega
  have b1 : b' ≤ b := by omega
  have c1 : c' ≤ c := by omega
  exact ⟨a1, b1, c1, by omega⟩

private lemma sorted_eq {a b c d a' b' c' d' : ℤ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h1' : a' < b') (h2' : b' < c') (h3' : c' < d')
    (h : ({a, b, c, d} : Finset ℤ) = {a', b', c', d'}) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h4 := sorted_le h1 h2 h3 h1' h2' h3' h.subset
  have h5 := sorted_le h1' h2' h3' h1 h2 h3 h.symm.subset
  omega

/-- The four possible orders of two pairs `a < b` and `c < d` with one difference. -/
private lemma order_cases {a b c d : ℤ} (h4 : a < b) (h6 : b - a = d - c)
    (h2 : b ≠ c) (h3 : d ≠ a) (h7 : a ≠ c) :
    (a < c ∧ (b < c ∨ d < a) ∧ b < c) ∨ (a < c ∧ ¬ (b < c ∨ d < a) ∧ c < b ∧ b < d) ∨
    (¬ a < c ∧ (b < c ∨ d < a) ∧ d < a) ∨
    (¬ a < c ∧ ¬ (b < c ∨ d < a) ∧ c < a ∧ a < d ∧ d < b) := by
  rcases lt_or_gt_of_ne h7 with p | p
  · rcases lt_or_gt_of_ne h2 with q | q
    · exact .inl ⟨p, .inl q, q⟩
    · exact .inr (.inl ⟨p, by omega, q, by omega⟩)
  · rcases lt_or_gt_of_ne h3 with q | q
    · exact .inr (.inr (.inl ⟨by omega, .inr q, q⟩))
    · exact .inr (.inr (.inr ⟨by omega, by omega, p, q, by omega⟩))

/-- A nondegenerate pair of pairs is determined by its four-set and its order type. -/
private lemma eq_of_same_type {a b c d a' b' c' d' : ℤ}
    (h4 : a < b) (h5 : c < d) (h6 : b - a = d - c) (h2 : b ≠ c) (h3 : d ≠ a) (h7 : a ≠ c)
    (i4 : a' < b') (i5 : c' < d') (i6 : b' - a' = d' - c') (i2 : b' ≠ c') (i3 : d' ≠ a')
    (i7 : a' ≠ c') (e : ({a, b, c, d} : Finset ℤ) = {a', b', c', d'}) (b1 : a < c ↔ a' < c')
    (b2 : b < c ∨ d < a ↔ b' < c' ∨ d' < a') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h := order_cases h4 h6 h2 h3 h7
  have i := order_cases i4 i6 i2 i3 i7
  rw [← b1, ← b2] at i
  have p1 : ∀ x y z w : ℤ, ({x, y, z, w} : Finset ℤ) = {x, z, y, w} := fun x y z w => by
    rw [insert_comm y z]
  have p2 : ∀ x y z w : ℤ, ({x, y, z, w} : Finset ℤ) = {z, w, x, y} := fun x y z w => by
    ext t; simp only [mem_insert, mem_singleton]
    exact or_assoc.symm.trans (or_comm.trans or_assoc)
  rcases h with ⟨u, v, h⟩ | ⟨u, v, h⟩ | ⟨u, v, h⟩ | ⟨u, v, h⟩ <;>
    simp only [u, v, true_and, false_and, not_true_eq_false, not_false_eq_true, false_or,
      or_false] at i
  · exact sorted_eq h4 h h5 i4 i i5 e
  · rw [p1 a, p1 a'] at e
    obtain ⟨r, s, t, u⟩ := sorted_eq u h.1 h.2 (b1.1 u) i.1 i.2 e
    exact ⟨r, t, s, u⟩
  · rw [p2 a, p2 a'] at e
    obtain ⟨r, s, t, u⟩ := sorted_eq h5 h h4 i5 i i4 e
    exact ⟨t, u, r, s⟩
  · rw [p2 a, p2 a', p1 c, p1 c'] at e
    obtain ⟨r, s, t, u⟩ := sorted_eq h.1 h.2.1 h.2.2 i.1 i.2.1 i.2.2 e
    exact ⟨s, u, r, t⟩

private lemma finite_fourSets (U : Finset ℤ) : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.Finite :=
  U.powerset.finite_toSet.subset fun _ hA => mem_powerset.2 hA.2

private lemma card_coll_le (U : Finset ℤ) : #(coll U) ≤
    4 * {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard + 3 * #(pairs U) := by
  classical
  let N := (finite_fourSets U).toFinset
  let D := {k ∈ coll U | k.1 = k.2}
  let A₁ := {k ∈ coll U | k.1.2 = k.2.1}
  let A₂ := {k ∈ coll U | k.2.2 = k.1.1}
  let F := {k ∈ coll U | k.1 ≠ k.2 ∧ k.1.2 ≠ k.2.1 ∧ k.2.2 ≠ k.1.1}
  have hcov : coll U ⊆ D ∪ A₁ ∪ A₂ ∪ F := by
    intro k hk
    simp only [D, A₁, A₂, F, mem_union, mem_filter, hk, true_and]
    tauto
  have hD : #D ≤ #(pairs U) := by
    refine card_le_card_of_injOn Prod.fst (fun k hk => ?_) fun k hk l hl h => ?_
    · exact (mem_coll.1 (mem_filter.1 hk).1).1.1
    · exact Prod.ext h ((mem_filter.1 hk).2.symm.trans (h.trans (mem_filter.1 hl).2))
  have hA₁ : #A₁ ≤ #(pairs U) := by
    refine card_le_card_of_injOn (fun k => (k.1.1, k.2.2)) (fun k hk => ?_) fun k hk l hl h => ?_
    · obtain ⟨hk, e⟩ := mem_filter.1 hk
      obtain ⟨⟨h1, h2⟩, -⟩ := mem_coll.1 hk
      rw [mem_pairs] at h1 h2
      exact mem_pairs.2 ⟨⟨h1.1.1, h2.1.2⟩, by dsimp only; omega⟩
    · obtain ⟨hk, e⟩ := mem_filter.1 hk
      obtain ⟨hl, e'⟩ := mem_filter.1 hl
      have h1 := (mem_coll.1 hk).2
      have h2 := (mem_coll.1 hl).2
      simp only [Prod.mk.injEq] at h
      ext <;> omega
  have hA₂ : #A₂ ≤ #(pairs U) := by
    refine card_le_card_of_injOn (fun k => (k.2.1, k.1.2)) (fun k hk => ?_) fun k hk l hl h => ?_
    · obtain ⟨hk, e⟩ := mem_filter.1 hk
      obtain ⟨⟨h1, h2⟩, -⟩ := mem_coll.1 hk
      rw [mem_pairs] at h1 h2
      exact mem_pairs.2 ⟨⟨h2.1.1, h1.1.2⟩, by dsimp only; omega⟩
    · obtain ⟨hk, e⟩ := mem_filter.1 hk
      obtain ⟨hl, e'⟩ := mem_filter.1 hl
      have h1 := (mem_coll.1 hk).2
      have h2 := (mem_coll.1 hl).2
      simp only [Prod.mk.injEq] at h
      ext <;> omega
  have hF : #F ≤ #(N ×ˢ (univ : Finset (Bool × Bool))) := by
    refine card_le_card_of_injOn (fun k => (({k.1.1, k.1.2, k.2.1, k.2.2} : Finset ℤ),
      decide (k.1.1 < k.2.1), decide (k.1.2 < k.2.1 ∨ k.2.2 < k.1.1)))
      (fun k hk => ?_) fun k hk l hl h => ?_
    · obtain ⟨hk, h1, h2, h3⟩ := mem_filter.1 hk
      obtain ⟨⟨h4, h5⟩, h6⟩ := mem_coll.1 hk
      rw [mem_pairs] at h4 h5
      have h7 : k.1.1 ≠ k.2.1 := fun e => h1 (Prod.ext e (by omega))
      refine mem_coe.2 (mem_product.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨⟨k.1.1, k.2.2, k.1.2, k.2.1, ?_, ?_, by omega⟩, ?_⟩, mem_univ _⟩)
      · ext x; simp only [mem_insert, mem_singleton]; tauto
      · have n1 : k.1.1 ≠ k.1.2 := by omega
        have n2 : k.1.2 ≠ k.2.2 := by omega
        have n3 : k.2.1 ≠ k.2.2 := by omega
        simp [card_insert_of_notMem, n1, n2, n3, h2, h7, h3.symm]
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [h4.1.1, h4.1.2, h5.1.1, h5.1.2]
    · obtain ⟨⟨a, b⟩, c, d⟩ := k
      obtain ⟨⟨a', b'⟩, c', d'⟩ := l
      obtain ⟨hk, h1, h2, h3⟩ := mem_filter.1 hk
      obtain ⟨⟨h4, h5⟩, h6⟩ := mem_coll.1 hk
      obtain ⟨hl, i1, i2, i3⟩ := mem_filter.1 hl
      obtain ⟨⟨i4, i5⟩, i6⟩ := mem_coll.1 hl
      have h4 := (mem_pairs.1 h4).2
      have h5 := (mem_pairs.1 h5).2
      have i4 := (mem_pairs.1 i4).2
      have i5 := (mem_pairs.1 i5).2
      dsimp only at h2 h3 h4 h5 h6 i2 i3 i4 i5 i6
      have h7 : a ≠ c := fun e => h1 (Prod.ext e (by dsimp only; omega))
      have i7 : a' ≠ c' := fun e => i1 (Prod.ext e (by dsimp only; omega))
      simp only [Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        eq_of_same_type h4 h5 h6 h2 h3 h7 i4 i5 i6 i2 i3 i7 h.1 h.2.1 h.2.2
      rfl
  have hN : #N = {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  rw [card_product, hN, card_univ, Fintype.card_prod, Fintype.card_bool] at hF
  have h1 := card_le_card hcov
  have h2 := card_union_le (D ∪ A₁ ∪ A₂) F
  have h3 := card_union_le (D ∪ A₁) A₂
  have h4 := card_union_le D A₁
  omega

/-- A set `U ⊆ [1, M]` contains at least about `|U|⁴ / (16 M)` additive four-sets. -/
theorem four_set_count (hU : U ⊆ Finset.Icc 1 (M : ℤ)) :
    (#U * (#U - 1)) ^ 2 ≤ 16 * M * {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard
      + 6 * M * (#U * (#U - 1)) := by
  have h1 := sq_card_pairs_le hU
  have h2 := Nat.mul_le_mul_left M (card_coll_le U)
  rw [← two_mul_card_pairs]
  nlinarith

/-- No edge of `G` lies in `A`. -/
private def EdgeFree (G : SimpleGraph ℤ) (A : Finset ℤ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b

/-- If few additive four-sets of `U ⊆ [1, M]` have no edge, and degrees and the number of four-sets
at an edge are bounded, then `|U|` is `O(√M)`. -/
theorem card_le_of_bounded_loads (hU : U ⊆ Finset.Icc 1 (M : ℤ))
    (hQ : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b}.ncard ≤ Q)
    (hΔ : ∀ x ∈ U, {y | y ∈ U ∧ G.Adj x y}.ncard ≤ Δ)
    (hT : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
      {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧ x ∈ A ∧ y ∈ A}.ncard ≤ T) :
    (#U * (#U - 1)) ^ 2 ≤ 16 * M * Q + 8 * M * (#U * Δ * T) + 6 * M * (#U * (#U - 1)) := by
  classical
  let N := (finite_fourSets U).toFinset
  let I := {A ∈ N | EdgeFree G A}
  let J := {A ∈ N | ¬ EdgeFree G A}
  let E := {e ∈ U ×ˢ U | G.Adj e.1 e.2}
  have hmem : ∀ {A}, A ∈ N ↔ IsAdditiveFour A ∧ A ⊆ U := (finite_fourSets U).mem_toFinset
  have hN : #N = {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  have hIJ : #I + #J = #N := card_filter_add_card_filter_not _
  have hI : #I ≤ Q := by
    rw [← Set.ncard_coe_finset]
    convert hQ using 2
    ext A
    rw [mem_coe, mem_filter, hmem, and_assoc]
    rfl
  have hE : #E ≤ Δ * #U := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun e he => (mem_product.1 (mem_filter.1 he).1).1) Δ fun x hx => ?_
    refine le_trans ?_ (hΔ x hx)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Prod.snd (fun e he => ?_) (fun e he f hf h => ?_)
      (U.finite_toSet.subset fun y hy => hy.1)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact ⟨(mem_product.1 h3).2, h2 ▸ h4⟩
    · exact Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) h
  have hJ : #J * 2 ≤ #E * T := by
    refine card_mul_le_card_mul (fun A (e : ℤ × ℤ) => e.1 ∈ A ∧ e.2 ∈ A) (fun A hA => ?_)
      fun e he => ?_
    · obtain ⟨hA, h⟩ := mem_filter.1 hA
      unfold EdgeFree at h
      push Not at h
      obtain ⟨a, ha, b, hb, hab⟩ := h
      have hs := (hmem.1 hA).2
      have hne : (a, b) ≠ (b, a) := fun e => hab.ne (congrArg Prod.fst e)
      rw [← card_pair hne]
      refine card_le_card fun e he => ?_
      rw [mem_insert, mem_singleton] at he
      rw [mem_bipartiteAbove]
      rcases he with rfl | rfl
      · exact ⟨mem_filter.2 ⟨mem_product.2 ⟨hs ha, hs hb⟩, hab⟩, ha, hb⟩
      · exact ⟨mem_filter.2 ⟨mem_product.2 ⟨hs hb, hs ha⟩, hab.symm⟩, hb, ha⟩
    · obtain ⟨he, h⟩ := mem_filter.1 he
      obtain ⟨h1, h2⟩ := mem_product.1 he
      refine le_trans ?_ (hT _ h1 _ h2 h)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun A hA => ?_)
        ((finite_fourSets U).subset fun A hA => ⟨hA.1, hA.2.1⟩)
      obtain ⟨hA, h3⟩ := (mem_bipartiteBelow _).1 (mem_coe.1 hA)
      have h4 := hmem.1 (mem_filter.1 hA).1
      exact ⟨h4.1, h4.2, h3⟩
  have h1 := four_set_count hU
  rw [← hN] at h1
  have h2 : 2 * #N ≤ 2 * Q + #U * Δ * T := by
    have := Nat.mul_le_mul_right T hE
    rw [mul_comm Δ] at this
    omega
  have h3 := Nat.mul_le_mul_left (8 * M) h2
  nlinarith

end ErdosSwarm.Erdos530HPerfect
