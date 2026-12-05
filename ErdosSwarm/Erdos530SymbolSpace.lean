import ErdosSwarm.Erdos530PrimeField
import Mathlib.Algebra.Module.Presentation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The modular relation space for Erdős problem 530

For a finite set `B`, `SymbolSpace F B` has a generator for each point and a relation for
each true equality of pair sums, including repeated summands. For a prime `p`, taking `F = ZMod p` gives
`V_p(B)` from §4 of `experiments/erdos530/lower-middle-energy/NOTES.md` and Proposition 7.2
of the October 2026 sidon-palomar report. The span is formed directly over `F`.

Lean checks the construction, its universal property and the count `classCount F B` of distinct
symbols. This count bounds the number of distinct labels of any sum-preserving map into an
`F`-vector space. For a finite field of odd characteristic, inequality (8) is Lean-checked
for every `h ≤ classCount F B`, including its real form for a restriction `B ⊆ A` at an odd
prime. `Erdos530SymbolAsymptotic.lean` derives the two conditional asymptotic bounds of §4
for a given sequence of primes and restrictions. The implication from popular differences
to a fixed gain in t-6d127193c0 remains open.
-/

namespace ErdosSwarm.Erdos530SymbolSpace

open Finset

variable {α : Type*} [AddCommMonoid α]

/-- A true equality of pair sums among the points of `B`. -/
structure SumRelation (B : Finset α) where
  a : B
  b : B
  c : B
  d : B
  equal_sum : (a : α) + b = (c : α) + d

/-- The presentation with one symbol per point and one linear equation per equal pair sum. -/
noncomputable def sumRelations (F : Type*) [Field F] (B : Finset α) : Module.Relations F where
  G := B
  R := SumRelation B
  relation r := (Finsupp.single r.a 1 + Finsupp.single r.b 1) -
    (Finsupp.single r.c 1 + Finsupp.single r.d 1)

/-- The free vector space on `B` modulo the span of its pair-sum relations. -/
abbrev SymbolSpace (F : Type*) [Field F] (B : Finset α) := (sumRelations F B).Quotient

variable (F : Type*) [Field F] (B : Finset α)

instance : FiniteDimensional F (SymbolSpace F B) := by
  have : Finite (sumRelations F B).G := inferInstanceAs (Finite B)
  exact Module.Finite.of_surjective (sumRelations F B).toQuotient
    (sumRelations F B).surjective_toQuotient

/-- The image of the basis vector for `b` in the quotient. -/
noncomputable def symbol (b : B) : SymbolSpace F B :=
  (sumRelations F B).toQuotient (Finsupp.single b 1)

/-- A labelling of the points respects every equal pair sum in the source. -/
def PreservesSums {V : Type*} [Add V] (f : B → V) : Prop :=
  ∀ a b c d : B, (a : α) + b = (c : α) + d → f a + f b = f c + f d

theorem symbol_preservesSums : PreservesSums B (symbol F B) := by
  intro a b c d h
  apply sub_eq_zero.mp
  simp only [symbol, ← map_add, ← map_sub]
  exact (sumRelations F B).toQuotient_relation (⟨a, b, c, d, h⟩ : SumRelation B)

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Every sum-preserving labelling extends uniquely to a linear map from the quotient. -/
theorem existsUnique_lift (f : B → V) (hf : PreservesSums B f) :
    ∃! L : SymbolSpace F B →ₗ[F] V, ∀ b : B, L (symbol F B b) = f b := by
  let s : (sumRelations F B).Solution V :=
    { var := f
      linearCombination_var_relation := fun r => by
        change Finsupp.linearCombination F f
          ((Finsupp.single r.a 1 + Finsupp.single r.b 1) -
            (Finsupp.single r.c 1 + Finsupp.single r.d 1)) = 0
        simp [hf r.a r.b r.c r.d r.equal_sum] }
  have hs (b : B) : s.fromQuotient (symbol F B b) = f b := s.π_single b
  refine ⟨s.fromQuotient, hs, ?_⟩
  intro L hL
  exact Module.Relations.Quotient.linearMap_ext fun b => (hL b).trans (hs b).symm

/-- If two symbols coincide in the relation space of a restriction `C ⊆ B`, their images
coincide in the relation space of `B`. -/
theorem symbol_eq_of_subset (F : Type*) [Field F] {α : Type*} [AddCommMonoid α]
    {C B : Finset α} (hCB : C ⊆ B) (c c' : C) (h : symbol F C c = symbol F C c') :
    symbol F B ⟨c, hCB c.2⟩ = symbol F B ⟨c', hCB c'.2⟩ := by
  let i (a : C) : B := ⟨a, hCB a.property⟩
  have hf : PreservesSums C (fun a => symbol F B (i a)) := fun a b c d hsum =>
    symbol_preservesSums F B (i a) (i b) (i c) (i d) hsum
  obtain ⟨L, hL, _⟩ := existsUnique_lift F C _ hf
  simpa only [hL] using congrArg L h

/-- The number of distinct symbols, denoted `d_p(B)` over the field of order `p`. -/
noncomputable def classCount : ℕ := by
  classical
  exact (univ.image (symbol F B)).card

/-- The finite image count equals the cardinality of the range of the symbol map. -/
theorem classCount_eq_card_range : classCount F B = Nat.card (Set.range (symbol F B)) := by
  classical
  rw [Nat.card_eq_card_toFinset, Set.toFinset_range, classCount]

theorem classCount_le_card : classCount F B ≤ B.card := by
  classical
  simpa [classCount] using card_image_le (s := univ) (f := symbol F B)

@[simp] theorem classCount_empty : classCount F (∅ : Finset α) = 0 :=
  Nat.eq_zero_of_le_zero (classCount_le_card F ∅)

/-- The canonical symbols distinguish at least as many points as any sum-preserving labelling. -/
theorem card_image_le_classCount [DecidableEq V] (f : B → V) (hf : PreservesSums B f) :
    (univ.image f).card ≤ classCount F B := by
  classical
  obtain ⟨L, hL, _⟩ := existsUnique_lift F B f hf
  calc
    (univ.image f).card = ((univ.image (symbol F B)).image L).card := by
      rw [image_image]
      exact congrArg Finset.card (image_congr fun b _ => (hL b).symm)
    _ ≤ classCount F B := card_image_le

/-- An injective sum-preserving labelling separates every symbol. -/
theorem classCount_eq_card_of_injective (f : B → V) (hf : PreservesSums B f)
    (hinj : Function.Injective f) : classCount F B = B.card := by
  classical
  apply le_antisymm (classCount_le_card F B)
  simpa [card_image_of_injective _ hinj] using card_image_le_classCount F B f hf

/-- Inequality (8), cleared of denominators, for any `h ≤ d_F(B)` over a finite field
of odd characteristic. Extend the canonical symbol map by zero off `B` to apply the
finite-field projection bound. -/
theorem exists_sidon_subset_of_classCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {α : Type*} [AddCommMonoid α] (B : Finset α)
    (h : ℕ) (hh : h ≤ classCount F B) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      (Fintype.card F) ^ 2 * h ≤ (Fintype.card F) ^ 3 * S.card + h.choose 2 := by
  classical
  let f (a : α) : SymbolSpace F B := if ha : a ∈ B then symbol F B ⟨a, ha⟩ else 0
  apply Erdos530PrimeField.exists_sidon_subset_of_modular_classes h2 B f ?_ h (hh.trans ?_)
  · intro a ha b hb c hc d hd hsum
    simpa only [f, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd] using
      symbol_preservesSums F B ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hsum
  · unfold classCount
    apply card_le_card
    intro y hy
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b, b.property, dif_pos b.property⟩

/-- Inequality (8) for a restriction `B ⊆ A` of a finite real set and every `h ≤ d_p(B)`
at an odd prime `p`. The asymptotic consequences appear in `Erdos530SymbolAsymptotic.lean`. -/
theorem exists_sidon_subset_real_of_classCount {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (A B : Finset ℝ) (hBA : B ⊆ A) (h : ℕ) (hh : h ≤ classCount (ZMod p) B) :
    ∃ S ⊆ A, IsSidon (S : Set ℝ) ∧
      ((h : ℝ) - (h.choose 2 : ℝ) / (p : ℝ) ^ 2) / p ≤ S.card := by
  obtain ⟨S, hSB, hSidon, hcard⟩ :=
    exists_sidon_subset_of_classCount (Erdos530PrimeField.two_ne_zero_zmod hp) B h hh
  rw [ZMod.card] at hcard
  refine ⟨S, hSB.trans hBA, hSidon, ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hreal : (p : ℝ) ^ 2 * h ≤ (p : ℝ) ^ 3 * S.card + h.choose 2 := by exact_mod_cast hcard
  field_simp
  linarith only [hreal]

/-- In the finite model of §4, the points of `C` occupy at most `classCount F C` classes in `B`. -/
theorem card_image_symbol_le_classCount (F : Type*) [Field F] {α : Type*} [AddCommMonoid α]
    {C B : Finset α} (hCB : C ⊆ B) [DecidableEq (SymbolSpace F B)] :
    ((univ : Finset C).image fun c : C => symbol F B ⟨c, hCB c.2⟩).card ≤ classCount F C := by
  apply card_image_le_classCount F C
  intro a b c d h
  exact symbol_preservesSums F B _ _ _ _ h

/-- Deletion costs at most one class per point. The structural implication in §6 remains open. -/
theorem classCount_le_classCount_add_card_sdiff (F : Type*) [Field F] {α : Type*}
    [AddCommMonoid α] [DecidableEq α] {C B : Finset α} (hCB : C ⊆ B) :
    classCount F B ≤ classCount F C + (B \ C).card := by
  classical
  let retained (c : C) := symbol F B ⟨c, hCB c.2⟩
  let removed (b : ↥(B \ C)) := symbol F B ⟨b, (mem_sdiff.mp b.2).1⟩
  have hcover : univ.image (symbol F B) ⊆ univ.image retained ∪ univ.image removed := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    by_cases hb : (b : α) ∈ C
    · exact mem_union_left _ (mem_image.mpr ⟨⟨b, hb⟩, mem_univ _, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨⟨b, mem_sdiff.mpr ⟨b.2, hb⟩⟩, mem_univ _, rfl⟩)
  calc
    classCount F B ≤ (univ.image retained ∪ univ.image removed).card := card_le_card hcover
    _ ≤ (univ.image retained).card + (univ.image removed).card := card_union_le _ _
    _ ≤ classCount F C + (B \ C).card := Nat.add_le_add (card_image_symbol_le_classCount F hCB)
      (by simpa using card_image_le (s := univ) (f := removed))

-- Four of the nine classes in the plane over F₃ give 36 ≤ 27|S| + 6.
example : ∃ S ⊆ (Finset.univ : Finset (ZMod 3 × ZMod 3)),
    IsSidon (S : Set (ZMod 3 × ZMod 3)) ∧ 2 ≤ S.card := by
  let B := (Finset.univ : Finset (ZMod 3 × ZMod 3))
  have hB : classCount (ZMod 3) B = 9 := by
    rw [classCount_eq_card_of_injective (ZMod 3) B Subtype.val
      (fun _ _ _ _ h => h) Subtype.val_injective]
    simp [B, Fintype.card_prod, ZMod.card]
  obtain ⟨S, hSB, hS, hcard⟩ :=
    exists_sidon_subset_of_classCount (F := ZMod 3) (by decide) B 4 (by omega)
  refine ⟨S, hSB, hS, ?_⟩
  norm_num [ZMod.card, Nat.choose] at hcard
  omega

end ErdosSwarm.Erdos530SymbolSpace
