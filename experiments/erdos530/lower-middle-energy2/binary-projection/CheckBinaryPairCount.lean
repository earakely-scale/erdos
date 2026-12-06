import ErdosSwarm

/-! # Root-import checks for ordered pairs with prescribed signed differences and sums -/

namespace CheckBinaryPairCount

open Finset ErdosSwarm.Erdos530BinaryPairCount ErdosSwarm.Erdos530SymbolSpace
open scoped Pointwise

noncomputable section

example {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (C D U : Finset ℝ)
    (f : C → V) (hf : PreservesSums C f) (hi : Function.Injective f) :
    ((C ×ˢ C).filter fun p => p.1 - p.2 ∈ D ∧ p.1 + p.2 ∈ U).card ^ 2 ≤
      C.card * D.card * U.card := card_prescribedPairs_sq_le C D U f hf hi

example (C D U : Finset ℝ) :
    prescribedPairs ∅ D U = ∅ ∧ prescribedPairs C ∅ U = ∅ ∧ prescribedPairs C D ∅ = ∅ := by
  simp [prescribedPairs]

private def points : Finset ℝ := {0, 1, 3, 4}
private def differences : Finset ℝ := {-1, 1}
private def totals : Finset ℝ := {1, 7}

-- The two ternary digits of each point are bits. Their sums have no ternary carry.
private def digits (x : ℝ) : ZMod 2 × ZMod 2 :=
  let n := ⌊x⌋₊
  ((n % 3 : ℕ), (n / 3 % 3 : ℕ))

private theorem preserves : PreservesSums points (fun a => digits a.1) := by
  have hadd : ∀ a ∈ points, ∀ b ∈ points, digits (a + b) = digits a + digits b := by
    norm_num [points, digits, forall_mem_insert, Prod.mk_add_mk]
  intro a b c d h
  rw [← hadd a a.2 b b.2, h, hadd c c.2 d d.2]

private theorem injective : Function.Injective (fun a : points => digits a.1) := by
  have hi : ∀ a ∈ points, ∀ b ∈ points, digits a = digits b → a = b := by
    norm_num [points, digits, forall_mem_insert, Prod.ext_iff]
  exact fun a b h => Subtype.ext (hi a a.2 b b.2 h)

private theorem four_pairs :
    prescribedPairs points differences totals = {(0, 1), (1, 0), (3, 4), (4, 3)} := by
  ext ⟨a, b⟩
  simp only [prescribedPairs, points, differences, totals, mem_filter, mem_product, mem_insert,
    mem_singleton, Prod.mk.injEq]
  grind

-- Both signs occur. The four counted pairs attain the bound 16 = 4 · 2 · 2.
example : (prescribedPairs points differences totals).card = 4 ∧
    (prescribedPairs points differences totals).card ^ 2 =
      points.card * differences.card * totals.card := by
  have hfour : (prescribedPairs points differences totals).card = 4 := by
    rw [four_pairs]
    norm_num [card_insert_of_notMem, Prod.ext_iff]
  refine ⟨hfour, le_antisymm (card_prescribedPairs_sq_le _ _ _ _ preserves injective) ?_⟩
  rw [hfour]
  norm_num [points, differences, totals, card_insert_of_notMem]

-- On every finite real source, the zero difference picks out precisely the diagonal.
example (C : Finset ℝ) :
    let D : Finset ℝ := {0}
    let U := C.image (fun a => 2 * a)
    prescribedPairs C D U = C.diag ∧
      (prescribedPairs C D U).card ^ 2 = C.card * D.card * U.card := by
  dsimp only
  have hd : prescribedPairs C {0} (C.image fun a => 2 * a) = C.diag := by
    ext ⟨a, b⟩
    simp only [prescribedPairs, mem_filter, mem_product, mem_singleton, sub_eq_zero, mem_diag]
    constructor
    · rintro ⟨⟨ha, _⟩, hab, _⟩
      exact ⟨ha, hab⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨⟨ha, ha⟩, rfl, mem_image.mpr ⟨a, ha, two_mul a⟩⟩
  refine ⟨hd, ?_⟩
  rw [hd, diag_card, card_singleton, Nat.mul_one, sq, card_image_of_injective]
  exact fun a b h => by linarith

-- Compute the symbols on the four-point restriction before inserting 2 into the ambient set.
example :
    let A := insert 2 points
    4 ^ 3 ≤ (A - A).card * (A + A).card := by
  have hc : classCount (ZMod 2) points = 4 := by
    rw [classCount_eq_card_of_injective (ZMod 2) points _ preserves injective]
    norm_num [points, card_insert_of_notMem]
  simpa only [← hc] using
    classCount_cube_le_card_sub_mul_card_add (A := insert 2 points) (subset_insert 2 points)

#print axioms ErdosSwarm.Erdos530BinaryPairCount.card_prescribedPairs_sq_le
#print axioms ErdosSwarm.Erdos530BinaryPairCount.classCount_cube_le_card_sub_mul_card_add

end

end CheckBinaryPairCount
