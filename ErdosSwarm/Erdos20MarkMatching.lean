import ErdosSwarm.Erdos20MarkStep

/-!
# From spread to disjoint members

For each of 2k buckets of l colors, count failures over all colorings.
At least half of all colorings contain a member in that bucket. Thus one
coloring contains a member in each of at least k different buckets.
-/

namespace ErdosSwarm.Erdos20.Mark

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {k l : ℕ}

/-- After marking F, at most a 1/(2s) fraction of the pairs still lack
a residual of size below s, if the initial sizes are below s times 2^|F|. -/
theorem iterate [Fintype β] (hT : StrictSpread (16 * Fintype.card β) T)
    (hc : Closed T Ω) (F : Finset β) (s : ℕ) (hs : 1 ≤ s)
    (hu : ∀ B ∈ T, B.card < s * 2 ^ F.card) :
    2 * s * #{p ∈ Ω ×ˢ T | ¬ Good T p.1 F s p.2} ≤ Ω.card * T.card := by
  induction F using Finset.induction_on generalizing s with
  | empty =>
    have h : (Ω ×ˢ T).filter (fun p => ¬ Good T p.1 ∅ s p.2) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp bad
      have ht := (mem_product.mp hp).2
      exact bad ⟨p.2, ht, by simpa [rest] using hu p.2 ht, filter_subset _ _⟩
    rw [h, card_empty, mul_zero]
    exact Nat.zero_le _
  | @insert a F ha ih =>
    have old := ih (2 * s) (by omega) (by
      intro B hb
      rw [show 2 * s * 2 ^ F.card = s * 2 ^ (insert a F).card by
        rw [card_insert_of_notMem ha, pow_succ]; ring]
      exact hu B hb)
    -- Either the old threshold already failed, or we just lost this pair.
    have lost := step hT hc hs ha
    let D := Ω ×ˢ T
    let E := D.filter fun p => ¬ Good T p.1 F (2 * s) p.2
    let L := D.filter fun p => Good T p.1 F (2 * s) p.2 ∧ ¬ Good T p.1 (insert a F) s p.2
    have cover : (D.filter fun p => ¬ Good T p.1 (insert a F) s p.2) ⊆ E ∪ L := by
      intro p hp
      obtain ⟨hd, hb⟩ := mem_filter.mp hp
      by_cases h : Good T p.1 F (2 * s) p.2
      · exact mem_union_right _ (mem_filter.mpr ⟨hd, h, hb⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hd, h⟩)
    apply (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans
    rw [mul_add]
    change 2 * (2 * s) * E.card ≤ _ at old
    change 4 * s * L.card ≤ _ at lost
    rw [show 4 * s = 2 * (2 * s) by omega] at lost
    rw [mul_assoc 2 (2 * s)] at old lost
    omega

/-- Color only the finite support. -/
private theorem colorings (T : Finset (Finset α)) (β : Type*) [Fintype β] [Nonempty β] :
    ∃ Ω : Finset (α → β), Ω.Nonempty ∧ Closed T Ω := by
  let U := T.biUnion id
  let b : β := Classical.arbitrary β
  let extend (g : ↥U → β) (x : α) := if h : x ∈ U then g ⟨x, h⟩ else b
  refine ⟨univ.image extend, ⟨_, mem_image_of_mem extend (mem_univ (fun _ => b))⟩, ?_⟩
  intro g hg A ha S hs a
  obtain ⟨p, -, rfl⟩ := mem_image.mp hg
  refine mem_image.mpr ⟨fun x => mark (extend p) S a x.val, mem_univ _, ?_⟩
  funext x
  by_cases h : x ∈ U
  · simp [extend, h]
  · have out : x ∉ S := fun e => h (subset_biUnion_of_mem id ha (hs e))
    simp [extend, h, mark, out]

private theorem half [Fintype β] (hT : StrictSpread (16 * Fintype.card β) T)
    (ht : T.Nonempty) (hc : Closed T Ω) (F : Finset β)
    (hu : ∀ B ∈ T, B.card < 2 ^ F.card) :
    Ω.card ≤ 2 * #{g ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, g x ∈ F} := by
  let P (g : α → β) := ∃ B ∈ T, ∀ x ∈ B, g x ∈ F
  have cov : (Ω.filter fun g => ¬ P g) ×ˢ T ⊆
      ((Ω ×ˢ T).filter fun p => ¬ Good T p.1 F 1 p.2) := by
    rintro ⟨g, A⟩ hp
    obtain ⟨hg, ha⟩ := mem_product.mp hp
    obtain ⟨ho, hn⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ho, ha⟩, ?_⟩
    rintro ⟨B, hb, small, -⟩
    refine hn ⟨B, hb, fun x hx => ?_⟩
    by_contra h
    have : (rest g F B).Nonempty := ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
    exact small.not_ge (card_pos.mpr this)
  have h := (Nat.mul_le_mul_left _ (card_le_card cov)).trans
    (iterate hT hc F 1 (by decide) (by simpa using hu))
  rw [card_product, mul_one, ← mul_assoc] at h
  have b := Nat.le_of_mul_le_mul_right h (card_pos.mpr ht)
  change Ω.card ≤ 2 * (Ω.filter P).card
  have := card_filter_add_card_filter_not (s := Ω) P
  omega

/-- Spread gives a matching even for a family of sets of different sizes. -/
theorem matching (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hT : StrictSpread (32 * k * l) T) (ht : T.Nonempty)
    (hu : ∀ B ∈ T, B.Nonempty ∧ B.card < 2 ^ l) :
    ∃ D ⊆ T, D.card = k ∧ (D : Set (Finset α)).PairwiseDisjoint id := by
  let I := Fin (2 * k)
  let β := I × Fin l
  have : Nonempty β := ⟨⟨⟨0, by omega⟩, ⟨0, hl⟩⟩⟩
  obtain ⟨Ω, ho, hc⟩ := colorings T β
  let P (g : α → β) (i : I) := ∃ B ∈ T, ∀ x ∈ B, (g x).1 = i
  have many (i : I) : Ω.card ≤ 2 * #{g ∈ Ω | P g i} := by
    let F : Finset β := {i} ×ˢ univ
    have size : F.card = l := by simp [F]
    have spread : StrictSpread (16 * Fintype.card β) T := by
      rw [show 16 * Fintype.card β = 32 * k * l by simp [β, I]; ring]
      exact hT
    have h := half spread ht hc F (by rw [size]; exact fun B hb => (hu B hb).2)
    have inF (x : β) : x ∈ F ↔ x.1 = i := by
      change x ∈ ({i} : Finset I) ×ˢ (univ : Finset (Fin l)) ↔ _
      rw [mem_product, mem_singleton, and_iff_left (mem_univ _)]
    simpa only [P, inF] using h
  let R g := #{i | P g i}
  obtain ⟨g, -, hmax⟩ := exists_max_image Ω R ho
  have big : k ≤ R g := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * Ω.card from
      Nat.mul_pos (by decide) (card_pos.mpr ho))
    calc
      2 * Ω.card * k = ∑ _i : I, Ω.card := by simp [I]; ring
      _ ≤ ∑ i : I, 2 * #{f ∈ Ω | P f i} := sum_le_sum fun i _ => many i
      _ = 2 * ∑ f ∈ Ω, R f := by
        rw [← mul_sum]
        simp only [R, card_filter]
        rw [sum_comm]
      _ ≤ 2 * ∑ _f ∈ Ω, R g := Nat.mul_le_mul_left _ (sum_le_sum hmax)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_assoc]
  obtain ⟨J, sub, size⟩ := exists_subset_card_eq big
  have pick (i : ↥J) : P g i.val := (mem_filter.mp (sub i.property)).2
  choose B hb mono using pick
  have disj (i j : ↥J) (ne : i ≠ j) : Disjoint (B i) (B j) :=
    disjoint_left.mpr fun x hx hy =>
      ne (Subtype.ext ((mono i x hx).symm.trans (mono j x hy)))
  have inj : Function.Injective B := by
    intro i j eq
    by_contra ne
    exact (hu _ (hb j)).1.ne_empty (disjoint_self.mp (eq ▸ disj i j ne))
  refine ⟨univ.image B, ?_, ?_, ?_⟩
  · intro A ha
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    exact hb i
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe, size]
  · intro A ha D hd ne
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hd
    exact disj i j fun eq => ne (congrArg B eq)

end ErdosSwarm.Erdos20.Mark
