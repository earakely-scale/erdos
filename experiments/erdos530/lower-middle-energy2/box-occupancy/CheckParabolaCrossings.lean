import ErdosSwarm

/-! # Root-import checks for the law of the covered abscissas -/

namespace CheckParabolaCrossings

open Finset ErdosSwarm.Erdos530ParabolaCrossings
open ErdosSwarm.Erdos530ParabolaUnion ErdosSwarm.Erdos530ParabolaSlice
open scoped BigOperators

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

example (f b : F → F) (m c : F) :
    (coveredAbscissas f b m c).card = (graphSlice (graphUnion f b) f (m, c)).card :=
  card_coveredAbscissas f b m c

example (m c : F) (b : {b : F → F // b m ≠ c}) (n : {n : F // n ≠ m}) :
    ((unselectedCrossingEquiv m c b).1 : F) = b.val m ∧
      (unselectedCrossingEquiv m c b).2 n = (b.val n - c) / (m - n) :=
  ⟨rfl, rfl⟩

example (f b : F → F) (m c : F) (h : b m ≠ c) :
    coveredAbscissas f b m c = univ.image (fun n : {n : F // n ≠ m} => (b n - c) / (m - n)) :=
  coveredAbscissas_of_ne f b m c h

example (f : F → F) (m c : F) (S : Finset F) :
    (univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c ⊆ S).card =
      (Fintype.card F - 1) * S.card ^ (Fintype.card F - 1) :=
  card_unselected_covered_subset f m c S

example (f : F → F) (m c : F) (S : Finset F) :
    ((univ.filter fun b : F → F => b m ≠ c ∧ coveredAbscissas f b m c = S).card : ℤ) =
      (↑(Fintype.card F - 1) : ℤ) * ∑ T ∈ S.powerset,
        (-1 : ℤ) ^ T.card * ((S \ T).card : ℤ) ^ (Fintype.card F - 1) :=
  card_unselected_covered_eq f m c S

example (f : F → F) (m c : F) :
    (univ.filter fun b : F → F => coveredAbscissas f b m c = univ).card =
      Fintype.card F ^ (Fintype.card F - 1) :=
  card_coveredAbscissas_eq_univ f m c

end FiniteField

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Enumerate actual plane intersections, including selected intercepts. -/
private def histogram {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (m c : F) : List ℕ :=
  (List.range (Fintype.card F + 1)).map fun k =>
    (univ.filter fun b : F → F => (graphSlice (graphUnion f b) f (m, c)).card = k).card

example : histogram (fun x : ZMod 3 => x ^ 2) 1 2 = [0, 6, 12, 9] := by decide +kernel
example : histogram (fun x : ZMod 2 => x) 1 0 = [0, 2, 2] := by decide +kernel

private def ternaryCovered (b : ZMod 3 → ZMod 3) := coveredAbscissas (fun x => x ^ 2) b 1 2

example :
    (univ.filter fun b : ZMod 3 → ZMod 3 => b 1 ≠ 2 ∧ ternaryCovered b ⊆ {0, 1}).card = 8 ∧
    (univ.filter fun b : ZMod 3 → ZMod 3 => b 1 ≠ 2 ∧ ternaryCovered b = {0, 1}).card = 4 ∧
    (univ.filter fun b : ZMod 3 → ZMod 3 => b 1 ≠ 2 ∧ ternaryCovered b ⊆ ∅).card = 0 ∧
    (univ.filter fun b : ZMod 3 → ZMod 3 => b 1 ≠ 2 ∧ ternaryCovered b ⊆ univ).card = 18 ∧
    (univ.filter fun b : ZMod 3 → ZMod 3 => b 1 ≠ 2 ∧ ternaryCovered b = univ).card = 0 := by
  decide +kernel

#print axioms ErdosSwarm.Erdos530ParabolaCrossings.card_coveredAbscissas
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.crossingEquiv
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.unselectedCrossingEquiv
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.coveredAbscissas_of_ne
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.coveredAbscissas_eq_univ_iff
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.card_coveredAbscissas_eq_univ
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.card_unselected_covered_subset
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.card_unselected_covered_eq
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.card_unselected_covered_card
#print axioms ErdosSwarm.Erdos530ParabolaCrossings.card_coveredAbscissas_card

end CheckParabolaCrossings
