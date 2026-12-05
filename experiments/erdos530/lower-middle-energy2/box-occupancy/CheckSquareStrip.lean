import ErdosSwarm

/-! # Root-import checks for the exact shared-shift probability -/

namespace CheckSquareStrip

open Finset ErdosSwarm.Erdos530SquareStrip ErdosSwarm.Erdos530SidonTranslate
open ErdosSwarm.Erdos530TemplateConcentration
open scoped Pointwise

section Prime

variable {p : ℕ} [Fact p.Prime]

-- Express membership from the image side and count both shift coordinates.
open Classical in
example (hp : 5 ≤ p) (D : Finset (ZMod p)) :
    ((univ.filter fun z : ZMod p × ZMod p => ∃ d ∈ D,
      (1 / 4 : ℝ) ≤ |(((squareStrip (ZMod p)).filter fun w => w - z ∈ verticalParabola d).card : ℝ) / p -
        ((squareStrip (ZMod p)).card : ℝ) / (p : ℝ) ^ 2|).card : ℝ) / (p : ℝ) ^ 2 =
      (D.card : ℝ) / p := by
  have h2 := ErdosSwarm.Erdos530PrimeField.two_ne_zero_zmod (p := p) (by omega)
  have h := shared_quarter_deviation_fraction h2 (by simpa using hp) D
  rw [eventFraction_eq_card] at h
  simpa only [translateHits_eq_card_filter_sub, Fintype.card_prod, ZMod.card, Nat.cast_mul, sq] using h

end Prime

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev F := ZMod 17
private def offsets : Finset F := {1, 4, 10, 16}

private def bad (D : Finset F) (z : F × F) : Prop :=
  ∃ d ∈ D, (1 / 4 : ℝ) ≤ |(translateHits (squareStrip F) (verticalParabola d) z : ℝ) / 17 -
    ((squareStrip F).card : ℝ) / 17 ^ 2|

open Classical in
private theorem bad_count (D : Finset F) : (univ.filter (bad D)).card = 17 * D.card := by
  calc
    _ = (univ ×ˢ (-D) : Finset (F × F)).card := by
      apply congrArg Finset.card
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_neg']
      simpa only [bad, ZMod.card, Nat.cast_ofNat] using
        exists_quarter_deviation_iff (F := F) (by decide) (by decide) D z
    _ = _ := by simp [ZMod.card]

open Classical in
example : (univ.filter (bad ∅)).card = 0 ∧ (univ.filter (bad offsets)).card = 68 ∧
    (univ.filter (bad univ)).card = 289 := by
  have hc : offsets.card = 4 := by decide +kernel
  norm_num [bad_count, hc, ZMod.card]

-- Evaluate the actual intersections in the plane at one common shift.
example : translateHits (squareStrip F) (verticalParabola 7) (5, 10) = 17 ∧
    translateHits (squareStrip F) (verticalParabola 8) (5, 10) = 9 ∧
    translateHits (squareStrip F) (verticalParabola 10) (5, 10) = 8 := by decide +kernel

example : (squareStrip F).card = 153 ∧ (verticalParabola (10 : F)).card = 17 ∧
    IsSidon (verticalParabola (10 : F) : Set (F × F)) := by
  refine ⟨?_, card_verticalParabola _, isSidon_verticalParabola (by decide) _⟩
  norm_num [card_squareStrip (F := F) (by decide), ZMod.card]

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Sweep the seven vertical displacements at a fixed horizontal displacement.
example : (List.ofFn fun b : Fin 7 =>
    translateHits (squareStrip (ZMod 7)) (verticalParabola 0) (3, (b.val : ZMod 7))) =
      [7, 3, 3, 4, 3, 4, 4] := by decide +kernel

-- Count the event directly over 49 shifts by clearing the quarter threshold.
private def bad7 (z : ZMod 7 × ZMod 7) : Bool :=
  ([0, 2, 5] : List (ZMod 7)).any fun d =>
    let I := squareStrip (ZMod 7)
    let H := translateHits I (verticalParabola d) z
    decide (49 ≤ 4 * ((7 : ℤ) * H - I.card).natAbs)

example : (univ.filter fun z => bad7 z).card = 21 := by decide +kernel

#print axioms ErdosSwarm.Erdos530SquareStrip.card_verticalParabola
#print axioms ErdosSwarm.Erdos530SquareStrip.isSidon_verticalParabola
#print axioms ErdosSwarm.Erdos530SquareStrip.twice_card_squareValues
#print axioms ErdosSwarm.Erdos530SquareStrip.twice_card_squareStrip
#print axioms ErdosSwarm.Erdos530SquareStrip.card_squareStrip
#print axioms ErdosSwarm.Erdos530SquareStrip.translateHits_of_zero
#print axioms ErdosSwarm.Erdos530SquareStrip.twice_translateHits_of_ne_zero
#print axioms ErdosSwarm.Erdos530SquareStrip.quarter_deviation_iff
#print axioms ErdosSwarm.Erdos530SquareStrip.exists_quarter_deviation_iff
#print axioms ErdosSwarm.Erdos530SquareStrip.card_shared_quarter_deviations
#print axioms ErdosSwarm.Erdos530SquareStrip.shared_quarter_deviation_fraction

end CheckSquareStrip
