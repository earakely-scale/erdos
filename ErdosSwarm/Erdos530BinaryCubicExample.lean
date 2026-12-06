import ErdosSwarm.Erdos530BinaryCubic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# A four-element field example for the binary cubic

The four low ternary digits of a source point give two coordinates in the basis
`(1, ω)` of `𝔽₄`, where `ω² = 1 + ω`. The sixteen binary digit strings label the
whole plane. Adjoining `81 = 3⁴` gives a second representative for its zero cell.
-/

namespace ErdosSwarm.Erdos530BinaryCubic.Example

open Finset Erdos530SymbolSpace

/-- The field obtained by adjoining a root of `X² + X + 1` to `𝔽₂`. -/
abbrev F₄ := QuadraticAlgebra (ZMod 2) 1 1

scoped instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

scoped instance : Fintype F₄ :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) (QuadraticAlgebra.equivProd 1 1).symm

scoped instance : CharP F₄ 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by decide)

/-- Two blocks of two binary digits, written in base three, plus one more point. -/
def source : Finset ℕ :=
  let block : Finset ℕ := {0, 1, 3, 4}
  insert 81 ((block ×ˢ block).image fun p => p.1 + 9 * p.2)

private def digit (n j : ℕ) : ZMod 2 := (n / 3 ^ j % 3 : ℕ)

/-- The coefficients of the two plane coordinates, read in order of increasing place. -/
def label (n : ℕ) : F₄ × F₄ :=
  (⟨digit n 0, digit n 1⟩, ⟨digit n 2, digit n 3⟩)

theorem label_preservesSums : PreservesSums source (fun n => label n.val) := by
  -- No pair of source digits produces a carry. This checks all 17² input pairs.
  have hadd : ∀ a ∈ source, ∀ b ∈ source, label (a + b) = label a + label b := by decide
  intro a b c d he
  rw [← hadd a a.2 b b.2, ← hadd c c.2 d d.2, he]

/-- All sixteen plane cells are occupied, and the zero cell has two representatives. -/
theorem occupied_cells :
    Fintype.card F₄ = 4 ∧ source.card = 17 ∧ (source.image label).card = 16 ∧
      source.image label = univ ∧ 0 ∈ source ∧ 81 ∈ source ∧ label 0 = label 81 := by decide

private theorem double_injective : Function.Injective fun a : ℕ => a + a := by
  simpa only [two_nsmul] using (nsmul_right_injective (M := ℕ) (by decide : 2 ≠ 0))

/-- Apply the extraction bound to the example with its repeated label. -/
theorem exists_four_sidon_representatives :
    ∃ S ⊆ source, IsSidon (S : Set ℕ) ∧ 4 ≤ S.card := by
  obtain ⟨S, hS, hsid, hcard⟩ :=
    exists_sidon_subset_of_plane_map double_injective source label label_preservesSums
  obtain ⟨hF, _, hcells, _⟩ := occupied_cells
  rw [hF, hcells] at hcard
  exact ⟨S, hS, hsid, by omega⟩

/-- Representatives of the four points on the unshifted cubic. -/
def lift : Finset ℕ := {0, 10, 12, 13}

theorem lift_bijOn : Set.BijOn label (lift : Set ℕ) (Set.range fun x : F₄ => (x, x ^ 3)) := by
  have hi : Set.InjOn label lift := card_image_iff.mp (by decide)
  have he : lift.image label = univ.image (fun x : F₄ => (x, x ^ 3)) := by decide
  have hset : label '' (lift : Set ℕ) = Set.range (fun x : F₄ => (x, x ^ 3)) := by
    simpa using congrArg (fun s : Finset (F₄ × F₄) => (s : Set (F₄ × F₄))) he
  exact hset ▸ hi.bijOn_image

/-- This specific lift has ten distinct unordered sums, including the four doubles. -/
theorem unshifted_lift :
    lift ⊆ source ∧ IsSidon (lift : Set ℕ) ∧
      ((lift ×ˢ lift).image fun p => p.1 + p.2).card = 10 := by
  have hsub : lift ⊆ source := by decide
  refine ⟨hsub, isSidon_of_weakSidon_labels double_injective lift label ?_
    lift_bijOn.injOn lift_bijOn.mapsTo cubic_isWeakSidon, by decide⟩
  intro a b c d h
  exact label_preservesSums ⟨a, hsub a.2⟩ ⟨b, hsub b.2⟩ ⟨c, hsub c.2⟩ ⟨d, hsub d.2⟩ h

end ErdosSwarm.Erdos530BinaryCubic.Example
