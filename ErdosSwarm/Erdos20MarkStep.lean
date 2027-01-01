import ErdosSwarm.Erdos20Spread

/-!
# A one-color step for spread families

In the spread approach to the sunflower bound, a label A is useful if
the marked points together with a short subset of A cover a member.
When one more color is marked, charge each unsuccessful halving to a
coloring in which we overwrite a minimal missing subset S. Any short
witness in the new coloring contains S among its previously unmarked
points. The new coloring already covers a member. Charge only to these
successful colorings and bound the number of possible S by pairing
each large subset of the witness with its small complement.
-/

namespace ErdosSwarm.Erdos20.Mark

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {F : Finset β} {a : β} {s : ℕ}

/-- Points of B not marked by the colors F. -/
def rest (g : α → β) (F : Finset β) (B : Finset α) := B.filter fun x => g x ∉ F

/-- A short residual contained in the label A suffices. -/
def Good (T : Finset (Finset α)) (g : α → β) (F : Finset β) (r : ℕ) (A : Finset α) :=
  ∃ B ∈ T, (rest g F B).card < r ∧ rest g F B ⊆ A

def mark (g : α → β) (S : Finset α) (a : β) (x : α) := if x ∈ S then a else g x

/-- We need only a finite set of colorings closed under recoloring subsets of members. -/
def Closed (T : Finset (Finset α)) (Ω : Finset (α → β)) :=
  ∀ g ∈ Ω, ∀ A ∈ T, ∀ S ⊆ A, ∀ a, mark g S a ∈ Ω

private theorem decode (T : Finset (Finset α)) (F : Finset β) (a : β) (b : ℕ) (hb : 1 ≤ b)
    (f : α → β) :
    ∃ W : Finset α, W.card < b ∧
      ((∃ B ∈ T, (rest f F B).card < b ∧ rest f (insert a F) B = ∅) →
       ∃ B ∈ T, (rest f F B).card < b ∧ rest f (insert a F) B = ∅ ∧ W = rest f F B) := by
  by_cases h : ∃ B ∈ T, (rest f F B).card < b ∧ rest f (insert a F) B = ∅
  · obtain ⟨B, hb, hc, he⟩ := h
    exact ⟨_, hc, fun _ => ⟨B, hb, hc, he, rfl⟩⟩
  · exact ⟨∅, by simp; omega, fun he => (h he).elim⟩

private theorem encode {b : ℕ} (ha : a ∉ F) {A : Finset α} {g : α → β}
    (old : Good T g F b A) (bad : ¬ Good T g (insert a F) s A) :
    ∃ S ⊆ A, s ≤ S.card ∧
      (∃ B ∈ T, (rest (mark g S a) F B).card < b ∧
        rest (mark g S a) (insert a F) B = ∅) ∧
      ∀ B ∈ T, (rest (mark g S a) F B).card < b →
        rest (mark g S a) (insert a F) B = ∅ → S ⊆ rest (mark g S a) F B := by
  let R := rest g (insert a F)
  let U := T.filter fun B => (rest g F B).card < b ∧ R B ⊆ A
  have hu : U.Nonempty := by
    obtain ⟨B, hb, hc, hs⟩ := old
    exact ⟨B, mem_filter.mpr ⟨hb, hc, fun x hx => hs (mem_filter.mpr
      ⟨(mem_filter.mp hx).1, fun e => (mem_filter.mp hx).2 (mem_insert_of_mem e)⟩)⟩⟩
  obtain ⟨B, hb, hmin⟩ := exists_min_image U (fun B => (R B).card) hu
  obtain ⟨ht, hc, hs⟩ := mem_filter.mp hb
  let S := R B
  -- The recoloring changes only colors outside F to another color outside F.
  have fixed (D) : rest (mark g S a) F D = rest g F D := by
    ext x
    simp only [rest, mem_filter]
    by_cases h : x ∈ S
    · have out : g x ∉ F := fun e => (mem_filter.mp h).2 (mem_insert_of_mem e)
      simp [mark, h, out, ha]
    · simp [mark, h]
  have missing (D) : rest (mark g S a) (insert a F) D = ∅ ↔ R D ⊆ S := by
    rw [eq_empty_iff_forall_notMem]
    constructor
    · intro h x hx
      by_contra e
      apply h x
      simpa [rest, mark, e] using (show x ∈ rest g (insert a F) D from hx)
    · intro h x hx
      by_cases e : x ∈ S
      · simp [rest, mark, e] at hx
      exact e (h (by simpa [R, rest, mark, e] using hx))
  refine ⟨S, hs, le_of_not_gt fun e => bad ⟨B, ht, e, hs⟩,
    ⟨B, ht, by rwa [fixed], (missing B).mpr Subset.rfl⟩, ?_⟩
  intro D hd hsmall hempty
  rw [fixed] at hsmall ⊢
  have sub := (missing D).mp hempty
  -- Any recovered witness misses a subset of S, hence all of S by minimality.
  have eq : R D = S := eq_of_subset_of_card_le sub
    (hmin D (mem_filter.mpr ⟨hd, hsmall, sub.trans hs⟩))
  intro x hx
  have hx' := mem_filter.mp (show x ∈ R D from eq.symm ▸ hx)
  exact mem_filter.mpr ⟨hx'.1, fun e => hx'.2 (mem_insert_of_mem e)⟩

variable [Fintype β]

private noncomputable def undo (f : α → β) (S : Finset α) (T : Finset (Finset α)) :=
  (univ ×ˢ (T.filter fun A => S ⊆ A)).image fun p : (↥S → β) × Finset α =>
    ((fun x => if h : x ∈ S then p.1 ⟨x, h⟩ else f x), p.2)

omit [DecidableEq β] in
private theorem undo_le {c : ℕ} (hc : 1 ≤ c) (f : α → β)
    (S : Finset α) (hd : s ≤ S.card)
    (sp : (c * Fintype.card β) ^ S.card * #{A ∈ T | S ⊆ A} < T.card) :
    c ^ s * (undo f S T).card ≤ T.card := by
  unfold undo
  apply (Nat.mul_le_mul_left _ card_image_le).trans
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_coe, ← mul_assoc]
  rw [mul_pow] at sp
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right hc hd))).trans sp.le

private theorem large_subsets (W : Finset α) (hw : W.card < 2 * s) :
    #{S ∈ W.powerset | s ≤ S.card} ≤ 4 ^ (s - 1) := by
  let P := fun S : Finset α => s ≤ S.card
  have half : (W.powerset.filter P).card ≤ (W.powerset.filter fun S => ¬ P S).card := by
    apply card_le_card_of_injOn (fun S => W \ S)
    · intro S hS
      obtain ⟨h, hd⟩ := mem_filter.mp hS
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩
      unfold P at *
      rw [card_sdiff_of_subset (mem_powerset.mp h)]
      omega
    · intro S hS R hR e
      have inv (A) (h : A ∈ W.powerset.filter P) : W \ (W \ A) = A := by
        rw [sdiff_sdiff_self_left, inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp h).1)]
      change W \ S = W \ R at e
      rw [← inv S hS, e, inv R hR]
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show W.card ≤ 2 * (s - 1) + 1 by omega)
  rw [pow_succ, pow_mul, show (2 : ℕ)^2 = 4 by decide] at bound
  have eq := card_filter_add_card_filter_not (s := W.powerset) P
  rw [card_powerset] at eq
  change (W.powerset.filter P).card ≤ _
  omega

/-- A lost pair can be encoded at a coloring which already covers a member. -/
theorem step_between_hits {b c : ℕ} (hc : 1 ≤ c) (hb : 1 ≤ b) (hu : b ≤ 2 * s)
    (hT : ∀ S : Finset α, s ≤ S.card → S.card < b →
      (c * Fintype.card β) ^ S.card * #{A ∈ T | S ⊆ A} < T.card)
    (closed : Closed T Ω) (ha : a ∉ F) :
    c ^ s * #{p ∈ Ω ×ˢ T | Good T p.1 F b p.2 ∧ ¬ Good T p.1 (insert a F) s p.2} ≤
      4 ^ (s - 1) * #{g ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, g x ∈ insert a F} * T.card := by
  choose W size recover using decode T F a b hb
  let L (f : α → β) := (W f).powerset.filter fun S => s ≤ S.card
  let U f := (L f).biUnion fun S => undo f S T
  let H := Ω.filter fun g => ∃ B ∈ T, ∀ x ∈ B, g x ∈ insert a F
  have small (f) : c ^ s * (U f).card ≤ 4 ^ (s - 1) * T.card := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    refine (sum_le_sum (s := L f) (g := fun _ => T.card)
      (fun S hS => undo_le hc f S (mem_filter.mp hS).2
        (hT S (mem_filter.mp hS).2 ((card_le_card
          (mem_powerset.mp (mem_filter.mp hS).1)).trans_lt (size f))))).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (large_subsets _ ((size f).trans_le hu))
  apply le_trans _ (show c ^ s * (H.biUnion U).card ≤ 4 ^ (s - 1) * H.card * T.card by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum, mul_comm _ H.card, mul_assoc]
    simpa using sum_le_sum (s := H) (fun f _ => small f))
  apply Nat.mul_le_mul_left
  apply card_le_card
  rintro ⟨g, A⟩ hp
  obtain ⟨hgt, old, bad⟩ := mem_filter.mp hp
  obtain ⟨hg, ht⟩ := mem_product.mp hgt
  obtain ⟨S, sub, lo, ex, all⟩ := encode ha old bad
  let f := mark g S a
  obtain ⟨D, hD, hsmall, empty, eq⟩ := recover f ex
  have hW : S ⊆ W f := eq.symm ▸ all D hD hsmall empty
  have hit : f ∈ H := by
    refine mem_filter.mpr ⟨closed g hg A ht S sub a, D, hD, fun x hx => ?_⟩
    by_contra out
    exact notMem_empty x (empty ▸ (show x ∈ rest f (insert a F) D from mem_filter.mpr ⟨hx, out⟩))
  refine mem_biUnion.mpr ⟨f, hit, mem_biUnion.mpr
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hW, lo⟩, mem_image.mpr
      ⟨(fun x => g x.val, A), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨ht, sub⟩⟩, ?_⟩⟩⟩
  refine Prod.ext ?_ rfl
  funext x
  by_cases h : x ∈ S <;> simp [mark, f, h]


/-- Full spread gives the dyadic case. -/
theorem step_to_hits {c : ℕ} (hc : 1 ≤ c) (hT : StrictSpread (c * Fintype.card β) T)
    (closed : Closed T Ω) (hs : 1 ≤ s) (ha : a ∉ F) :
    c ^ s * #{p ∈ Ω ×ˢ T | Good T p.1 F (2 * s) p.2 ∧ ¬ Good T p.1 (insert a F) s p.2} ≤
      4 ^ (s - 1) * #{g ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, g x ∈ insert a F} * T.card :=
  step_between_hits hc (by omega) le_rfl
    (fun S lo _ => hT S (card_pos.mp (hs.trans lo))) closed ha

/-- The fraction of pairs lost in halving the residual threshold is at most 1/(4s). -/
theorem step_between {b : ℕ} (hb : 1 ≤ b) (hu : b ≤ 2 * s)
    (hT : ∀ S : Finset α, s ≤ S.card → S.card < b →
      (16 * Fintype.card β) ^ S.card * #{A ∈ T | S ⊆ A} < T.card)
    (hc : Closed T Ω)
    (hs : 1 ≤ s) (ha : a ∉ F) :
    4 * s * #{p ∈ Ω ×ˢ T | Good T p.1 F b p.2 ∧ ¬ Good T p.1 (insert a F) s p.2}
      ≤ Ω.card * T.card := by
  have cost : 4 * s * 4 ^ (s - 1) ≤ 16 ^ s := by
    have h : 4 * s ≤ 4 ^ s := by
      clear hu hT
      induction s, hs using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    exact (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) (Nat.sub_le s 1))).trans
      (by rw [← mul_pow, show (4 : ℕ) * 4 = 16 by decide])
  have h := step_between_hits (by decide : 1 ≤ 16) hb hu hT hc ha
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 ^ (s - 1))
  rw [← mul_assoc, mul_comm _ (4 * s)]
  refine (Nat.mul_le_mul_right _ cost).trans (h.trans ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_filter_le _ _))

/-- The fraction of pairs lost in halving the residual threshold is at most 1/(4s). -/
theorem step (hT : StrictSpread (16 * Fintype.card β) T) (hc : Closed T Ω)
    (hs : 1 ≤ s) (ha : a ∉ F) :
    4 * s * #{p ∈ Ω ×ˢ T | Good T p.1 F (2 * s) p.2 ∧ ¬ Good T p.1 (insert a F) s p.2}
      ≤ Ω.card * T.card := by
  exact step_between (by omega) le_rfl
    (fun S lo _ => hT S (card_pos.mp (hs.trans lo))) hc hs ha

end ErdosSwarm.Erdos20.Mark
