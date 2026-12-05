import ErdosSwarm

/-!
# Affine-span bounds for finite boxes

In the eight-by-eight square over the field of order eleven, the two unit
vectors together with the origin span all 64 points. Three points of the
bottom row span exactly its eight points.
-/

namespace Erdos530BoxSpanCheck

open Finset ErdosSwarm.Erdos530ProjectionMoments ErdosSwarm.Erdos530BoxSpan
open scoped Classical

example {F : Type*} [Field F] [DecidableEq F] {r b : ℕ} (X T : Finset (Fin r → F))
    (hb : 1 ≤ b) (hX : ∀ i, (X.image fun x => x i).card ≤ b) (hT : T ∈ X.powersetCard 3) :
    spanCount F X T ≤ b ^ 2 :=
  spanCount_le_sq_of_coord_card hb hX hT

example {p r : ℕ} [Fact p.Prime] {X T : Finset (Fin r → ZMod p)}
    (hX : ∀ x ∈ X, ∀ i, (x i).val < 8) (hT : T ∈ X.powersetCard 3) :
    spanCount (ZMod p) X T ≤ 64 :=
  spanCount_le_64_of_digit_box hX hT

/-- Reducing integer digits 0 through 7 gives the required modular box. -/
example {p r : ℕ} [Fact p.Prime] (hp : 7 < p) (A : Finset (Fin r → ℕ))
    (hA : ∀ a ∈ A, ∀ i, a i < 8) {T : Finset (Fin r → ZMod p)}
    (hT : T ∈ (A.image fun a i => (a i : ZMod p)).powersetCard 3) :
    spanCount (ZMod p) (A.image fun a i => (a i : ZMod p)) T ≤ 64 := by
  apply spanCount_le_64_of_digit_box _ hT
  intro x hx i
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  have hd := hA a ha i
  simpa only [ZMod.val_natCast_of_lt (show a i < p by omega)] using hd

private abbrev K := ZMod 11
private abbrev V := Fin 2 → K
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def square : Finset V :=
  Fintype.piFinset fun _ => (univ : Finset K).filter fun d => d.val < 8

private def right : V := ![1, 0]
private def up : V := ![0, 1]

private def corners : Finset V := {0, right, up}
private def rowTriple : Finset V := {0, right, (2 : K) • right}

private theorem mem_span_corners (x : V) : x ∈ affineSpan K (corners : Set V) := by
  change x ∈ (affineSpan K (corners : Set V) : Set V)
  rw [show (corners : Set V) = insert 0 {right, up} by simp [corners], affineSpan_insert_zero]
  have hx : x 0 • right + x 1 • up = x := by
    funext i
    fin_cases i <;> simp [right, up, Pi.add_apply]
  rw [← hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

example : corners ∈ square.powersetCard 3 ∧ spanCount K square corners = 64 := by
  constructor
  · apply mem_powersetCard.mpr
    constructor
    · simp only [corners, insert_subset_iff, singleton_subset_iff]
      decide
    · decide
  · rw [spanCount, filter_true_of_mem fun x _ => mem_span_corners x, square, Fintype.card_piFinset]
    decide

private theorem mem_span_rowTriple (x : V) : x ∈ affineSpan K (rowTriple : Set V) ↔ x 1 = 0 := by
  change x ∈ (affineSpan K (rowTriple : Set V) : Set V) ↔ _
  rw [show (rowTriple : Set V) = insert 0 {right, (2 : K) • right} by simp [rowTriple],
    affineSpan_insert_zero]
  constructor
  · intro hx
    have hker : Submodule.span K {right, (2 : K) • right} ≤
        (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1).ker := by
      apply Submodule.span_le.mpr
      intro u hu
      rcases (Set.mem_insert_iff.mp hu) with rfl | hl
      · rfl
      · obtain rfl := Set.mem_singleton_iff.mp hl
        simp [right, LinearMap.mem_ker]
    exact hker hx
  · intro h
    have hx : x 0 • right = x := by
      funext i
      fin_cases i <;> simp [right, Pi.smul_apply, h]
    rw [← hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

example : rowTriple ∈ square.powersetCard 3 ∧ spanCount K square rowTriple = 8 := by
  constructor
  · apply mem_powersetCard.mpr
    constructor
    · simp only [rowTriple, insert_subset_iff, singleton_subset_iff]
      decide
    · decide
  · unfold spanCount
    trans (square.filter fun x => x 1 = 0).card
    · exact congrArg Finset.card (filter_congr fun x _ => mem_span_rowTriple x)
    · decide

end Erdos530BoxSpanCheck
