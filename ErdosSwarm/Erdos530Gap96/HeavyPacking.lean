import ErdosSwarm.Erdos530Gap103.IncidenceDiscard

/-!
# Packing integer isometries with bounded common hits

An isometry is heavy if it sends at least `H` points of `B` into `S`. When distinct
isometries have at most `J` common hits and `2 |B| J ≤ H²`, there are at most `2 |B| / H`
heavy isometries. After adding their inverses, at most `8 |B|² J / H²` points of `B`
have two distinct listed maps. This is the first step of W3 in the 24/25 plan.
[Distance packing, §3](../../experiments/erdos530/upper-deletion-sharper/NOTES.md)
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap103

noncomputable section

/-- Enumerate isometries by their sign and one hit, then retain those with at least `H` hits. -/
def heavyIsometries (S B : Finset ℕ) (H : ℝ) : Finset (Bool × ℤ) :=
  ((univ : Finset Bool).biUnion fun s =>
    (B ×ˢ S).image fun p => Discard.via s p.1 p.2).filter
      fun g => H ≤ ((hits S B g).card : ℝ)

/-- A positive threshold ensures every heavy isometry occurs in the finite enumeration. -/
theorem mem_heavyIsometries {S B : Finset ℕ} {H : ℝ} (hH : 0 < H) (g : Bool × ℤ) :
    g ∈ heavyIsometries S B H ↔ H ≤ ((hits S B g).card : ℝ) := by
  refine ⟨fun hg => (mem_filter.mp hg).2, fun hg => mem_filter.mpr ⟨?_, hg⟩⟩
  have hpos : 0 < (hits S B g).card := by exact_mod_cast hH.trans_le hg
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  obtain ⟨hxB, a, ha, he⟩ := mem_hits.mp hx
  refine mem_biUnion.mpr ⟨g.1, mem_univ _, mem_image.mpr ⟨(x, a), mem_product.mpr ⟨hxB, ha⟩, ?_⟩⟩
  exact iso_injective_of_sign rfl ((Discard.iso_via g.1 x a).trans he.symm)

/-- Count the marks at each point of `B`. Diagonal pairs of maps give `h` common marks,
and off-diagonal pairs give at most `J`. -/
private theorem mark_moment_le {ι : Type*} (T : Finset ι) (B : Finset ℕ) (mark : ι → Finset ℕ)
    {h : ℕ} {J : ℝ} (hB : ∀ g ∈ T, mark g ⊆ B) (hrow : ∀ g ∈ T, (mark g).card = h)
    (hpair : ∀ g ∈ T, ∀ k ∈ T, g ≠ k → ((mark g ∩ mark k).card : ℝ) ≤ J) :
    ((T.card : ℝ) * h) ^ 2 ≤ B.card * (T.card * h + T.card * ((T.card : ℝ) - 1) * J) := by
  classical
  let a (g : ι) (x : ℕ) : ℝ := if x ∈ mark g then 1 else 0
  have indicator_sum (C : Finset ℕ) (hC : C ⊆ B) :
      (∑ x ∈ B, if x ∈ C then (1 : ℝ) else 0) = C.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hC]
  have row (g : ι) (hg : g ∈ T) : ∑ x ∈ B, a g x = (h : ℝ) := by
    exact (indicator_sum _ (hB g hg)).trans (by rw [hrow g hg])
  have overlap (g k : ι) (hg : g ∈ T) :
      ∑ x ∈ B, a g x * a k x = ((mark g ∩ mark k).card : ℝ) := by
    calc
      _ = ∑ x ∈ B, if x ∈ mark g ∩ mark k then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ mark g <;> by_cases hy : x ∈ mark k <;> simp [a, hx, hy]
      _ = _ := indicator_sum _ (inter_subset_left.trans (hB g hg))
  have upper (g : ι) (hg : g ∈ T) (k : ι) (hk : k ∈ T) :
      ∑ x ∈ B, a g x * a k x ≤ (if g = k then (h : ℝ) - J else 0) + J := by
    rw [overlap g k hg]
    by_cases he : g = k
    · subst k
      simp [hrow g hg]
    · simpa [he] using hpair g hg k hk he
  have first : ∑ x ∈ B, ∑ g ∈ T, a g x = (T.card : ℝ) * h := by
    rw [sum_comm, sum_congr rfl row, sum_const, nsmul_eq_mul]
  have second : ∑ x ∈ B, (∑ g ∈ T, a g x) ^ 2 ≤
      (T.card : ℝ) * h + T.card * ((T.card : ℝ) - 1) * J := by
    calc
      _ = ∑ g ∈ T, ∑ k ∈ T, ∑ x ∈ B, a g x * a k x := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ g ∈ T, ∑ k ∈ T, ((if g = k then (h : ℝ) - J else 0) + J) :=
        sum_le_sum fun g hg => sum_le_sum fun k hk => upper g hg k hk
      _ = ∑ _g ∈ T, ((h : ℝ) - J + T.card * J) :=
        sum_congr rfl fun g hg => by simp [sum_add_distrib, hg]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun x => ∑ g ∈ T, a g x)
  rw [first] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _))

private theorem common_hit_bound_nonneg {S B : Finset ℕ} {J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J) :
    0 ≤ J :=
  (Nat.cast_nonneg _).trans (hpair (false, 0) (true, 0) (by decide))

/-- Marking `⌈H⌉` hits of every heavy isometry bounds the size of the whole heavy family. -/
theorem heavyIsometries_card_le {S B : Finset ℕ} {H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hH : 1 ≤ H) (hsep : 2 * (B.card : ℝ) * J ≤ H ^ 2) :
    ((heavyIsometries S B H).card : ℝ) ≤ 2 * B.card / H := by
  classical
  let T := heavyIsometries S B H
  let h := ⌈H⌉₊
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hceil : H ≤ (h : ℝ) := Nat.le_ceil _
  choose mark hmark hcard using fun g : Bool × ℤ =>
    exists_subset_card_eq (min_le_right h (hits S B g).card)
  have hrow (g : Bool × ℤ) (hg : g ∈ T) : (mark g).card = h := by
    have hh : h ≤ (hits S B g).card := Nat.ceil_le.mpr ((mem_heavyIsometries hHpos g).mp hg)
    rw [hcard, min_eq_left hh]
  have hcs := mark_moment_le T B mark
    (fun g _ x hx => (mem_hits.mp (hmark g hx)).1) hrow
    (fun g _ k _ hne => (Nat.cast_le.mpr (card_le_card (inter_subset_inter (hmark g) (hmark k)))).trans
      (hpair g k hne))
  change (T.card : ℝ) ≤ 2 * B.card / H
  rw [le_div_iff₀ hHpos]
  by_cases hempty : T.card = 0
  · simp [hempty]
  have hT : 0 < (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hempty
  have hsep' := mul_le_mul_of_nonneg_right
    (hsep.trans (pow_le_pow_left₀ hHpos.le hceil 2)) (sq_nonneg (T.card : ℝ))
  have hJ := common_hit_bound_nonneg hpair
  have hrem : 0 ≤ (B.card : ℝ) * T.card * J := by positivity
  have hsquare : (T.card * (h : ℝ)) * (T.card * h) ≤ (2 * B.card) * (T.card * h) := by
    nlinarith only [hcs, hsep', hrem]
  exact (mul_le_mul_of_nonneg_left hceil hT.le).trans
    (le_of_mul_le_mul_right hsquare (mul_pos hT (hHpos.trans_le hceil)))

/-- Count each outsider with two listed hits in both orders of the two distinct maps. -/
private theorem twice_card_double_hits_le {S B : Finset ℕ} {J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ)
    (hZ : ∀ x ∈ Z, ∃ g ∈ Λ, ∃ k ∈ Λ, g ≠ k ∧ x ∈ hits S B g ∧ x ∈ hits S B k) :
    2 * (Z.card : ℝ) ≤ (Λ.card : ℝ) ^ 2 * J := by
  classical
  let sees (x : ℕ) (p : (Bool × ℤ) × (Bool × ℤ)) :=
    p.1 ≠ p.2 ∧ x ∈ hits S B p.1 ∧ x ∈ hits S B p.2
  have two (x : ℕ) (hx : x ∈ Z) : (2 : ℝ) ≤ ((Λ ×ˢ Λ).bipartiteAbove sees x).card := by
    obtain ⟨g, hg, k, hk, hne, h, h'⟩ := hZ x hx
    have ht : 1 < ((Λ ×ˢ Λ).bipartiteAbove sees x).card := one_lt_card.mpr
      ⟨(g, k), mem_filter.mpr ⟨mk_mem_product hg hk, hne, h, h'⟩,
       (k, g), mem_filter.mpr ⟨mk_mem_product hk hg, hne.symm, h', h⟩,
       fun he => hne (congrArg Prod.fst he)⟩
    exact_mod_cast (show 2 ≤ _ from ht)
  have common (p : (Bool × ℤ) × (Bool × ℤ)) (_ : p ∈ Λ ×ˢ Λ) :
      ((Z.bipartiteBelow sees p).card : ℝ) ≤ J := by
    by_cases he : p.1 = p.2
    · simpa [bipartiteBelow, sees, he] using common_hit_bound_nonneg hpair
    · have hsub : Z.bipartiteBelow sees p ⊆ hits S B p.1 ∩ hits S B p.2 :=
        fun x hx => mem_inter.mpr (mem_filter.mp hx).2.2
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hpair p.1 p.2 he)
  simpa [nsmul_eq_mul, sq, mul_comm (2 : ℝ)] using card_nsmul_le_card_nsmul sees two common

/-- Close the heavy maps under inversion. Away from `Z`, at most one listed map sends an
outsider into the seed. The cardinality bound includes equality in the packing hypothesis. -/
theorem packed_heavy_list_of_common_hits {S B : Finset ℕ} {H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hH : 1 ≤ H) (hsep : 2 * (B.card : ℝ) * J ≤ H ^ 2) :
    ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ), Z ⊆ B ∧
      (Z.card : ℝ) ≤ 8 * (B.card : ℝ) ^ 2 * J / H ^ 2 ∧
      (Λ.card : ℝ) ≤ 4 * B.card / H ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ (∀ g ∉ Λ, ((hits S B g).card : ℝ) < H) ∧
      ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ k ∈ Λ, x ∈ hits S B g → x ∈ hits S B k → g = k := by
  classical
  let T := heavyIsometries S B H
  let Λ := T ∪ T.image isoInv
  let Z := B.filter fun x => ∃ g ∈ Λ, ∃ k ∈ Λ, g ≠ k ∧ x ∈ hits S B g ∧ x ∈ hits S B k
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hcards : (Λ.card : ℝ) ≤ T.card + (T.card : ℝ) := by
    exact_mod_cast (card_union_le T (T.image isoInv)).trans (Nat.add_le_add_left card_image_le _)
  have hT : (T.card : ℝ) ≤ 2 * B.card / H := heavyIsometries_card_le hpair hH hsep
  have hΛ : (Λ.card : ℝ) ≤ 4 * B.card / H := calc
    _ ≤ T.card + (T.card : ℝ) := hcards
    _ ≤ 2 * B.card / H + 2 * B.card / H := add_le_add hT hT
    _ = _ := by ring
  refine ⟨Λ, Z, filter_subset _ _, ?_, hΛ, ?_, ?_, ?_⟩
  · have hcount := twice_card_double_hits_le hpair Λ Z (fun _ hx => (mem_filter.mp hx).2)
    have hsquare := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg Λ.card) hΛ 2)
      (common_hit_bound_nonneg hpair)
    have hscale : (4 * (B.card : ℝ) / H) ^ 2 * J = 2 * (8 * (B.card : ℝ) ^ 2 * J / H ^ 2) := by
      ring
    linarith only [hcount, hsquare, hscale]
  · intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact mem_union_right _ (mem_image_of_mem _ hg)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
      rw [isoInv_isoInv]
      exact mem_union_left _ hk
  · intro g hg
    exact lt_of_not_ge fun hh => hg (mem_union_left _ ((mem_heavyIsometries hHpos g).mpr hh))
  · intro x hx g hg k hk h kx
    by_contra hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, g, hg, k, hk, hne, h, kx⟩)

end

end ErdosSwarm.Erdos530Gap96
