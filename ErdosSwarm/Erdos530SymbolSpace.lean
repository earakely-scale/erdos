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
`F`-vector space. Applying inequality (8) with `h ≤ classCount F B` is a follow-up task. The
asymptotic consequences of (8) are proved on paper. The implication from popular differences
to a fixed gain in task t-6d127193c0 remains open.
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

end ErdosSwarm.Erdos530SymbolSpace
