import ErdosSwarm

/-! # Root-import checks for a union of parabolas with prescribed intercepts -/

namespace CheckParabolaUnion

open Finset ErdosSwarm.Erdos530ParabolaUnion ErdosSwarm.Erdos530ParabolaSlice
open ErdosSwarm.Erdos530SidonTranslate ErdosSwarm.Erdos530SquareStrip
open scoped BigOperators Pointwise

section ArbitraryField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

example (B : Finset (F × F)) :
    (univ.filter fun b : F → F => Disjoint B (graphUnion (fun x => x ^ 2) b)).card =
      ∏ m : F, (Fintype.card F - (B.image fun z => z.2 - z.1 ^ 2 - m * z.1).card) :=
  card_disjoint_graphUnion _ _

example (b : F → F) (m c : F) :
    graphSlice univ (fun x => x ^ 2) (m, c) ⊆ graphUnion (fun x => x ^ 2) b ↔
      c = b m :=
  graphSlice_subset_graphUnion_iff _ _ _ _

example (b : F → F) (a h d : F) :
    (a, h) +ᵥ verticalParabola d ⊆ graphUnion (fun x => x ^ 2) b ↔
      h = b (-(2 * a)) - a ^ 2 - d :=
  vadd_verticalParabola_subset_iff _ _ _

example (b : F → F) (D : Finset F) :
    (univ.filter fun z : F × F => ∃ d ∈ D,
      z +ᵥ verticalParabola d ⊆ graphUnion (fun x => x ^ 2) b).card =
      Fintype.card F * D.card :=
  card_full_shifts _ _

example (b : F → F) (D : Finset F) :
    (univ.filter fun z : F × F => ∃ d ∈ D,
      translateHits (graphUnion (fun x => x ^ 2) b) (verticalParabola d) z = Fintype.card F).card =
      Fintype.card F * D.card := by
  simpa only [vadd_verticalParabola_subset_iff, translateHits_eq_full_iff] using card_full_shifts b D

example (h2 : (2 : F) ≠ 0) (d : F) (z : F × F) :
    IsSidon (↑(z +ᵥ verticalParabola d) : Set (F × F)) := by
  rw [vadd_verticalParabola]
  exact isSidon_parabolaSlice h2 _ _

end ArbitraryField

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3

private def missedBy (B : Finset (F × F)) : ℕ :=
  (univ.filter fun b : F → F => Disjoint B (graphUnion (fun x => x ^ 2) b)).card

-- Count functions directly. The two pairs differ only in whether the second
-- point shares the first point's abscissa.
example : missedBy ∅ = 27 ∧ missedBy univ = 0 ∧ missedBy {(0, 0)} = 8 ∧
    missedBy {(0, 0), (1, 1)} = 2 ∧ missedBy {(0, 0), (0, 1)} = 1 := by decide +kernel

private def ternaryUnion := graphUnion (fun x : F => x ^ 2) (fun m => m ^ 2 + m)

private def fullShifts (D : Finset F) : ℕ :=
  (univ.filter fun z : F × F => ∃ d ∈ D, z +ᵥ verticalParabola d ⊆ ternaryUnion).card

example : ternaryUnion.card = 6 ∧ fullShifts ∅ = 0 ∧ fullShifts {0, 2} = 6 ∧
    fullShifts univ = 9 := by decide +kernel

example : translateHits ternaryUnion (verticalParabola 0) (1, 2) = 1 ∧
    translateHits ternaryUnion (verticalParabola 1) (1, 2) = 2 ∧
    translateHits ternaryUnion (verticalParabola 2) (1, 2) = 3 := by decide +kernel

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

-- In characteristic two every horizontal displacement preserves slope zero.
private def binaryUnion := graphUnion (fun x : ZMod 2 => x ^ 2) (fun m => 1 + m)

example : binaryUnion.card = 3 ∧
    translateHits binaryUnion (verticalParabola 0) (1, 0) = 2 ∧
    translateHits binaryUnion (verticalParabola 1) (1, 0) = 1 ∧
    translateHits binaryUnion (verticalParabola 0) (1, 1) = 1 ∧
    translateHits binaryUnion (verticalParabola 1) (1, 1) = 2 := by decide +kernel

#print axioms ErdosSwarm.Erdos530ParabolaUnion.mem_graphUnion
#print axioms ErdosSwarm.Erdos530ParabolaUnion.disjoint_graphUnion_iff
#print axioms ErdosSwarm.Erdos530ParabolaUnion.card_disjoint_graphUnion
#print axioms ErdosSwarm.Erdos530ParabolaUnion.graphSlice_subset_graphUnion_iff
#print axioms ErdosSwarm.Erdos530ParabolaUnion.vadd_verticalParabola
#print axioms ErdosSwarm.Erdos530ParabolaUnion.vadd_verticalParabola_subset_iff
#print axioms ErdosSwarm.Erdos530ParabolaUnion.translateHits_eq_full_iff
#print axioms ErdosSwarm.Erdos530ParabolaUnion.card_full_shifts

end CheckParabolaUnion
