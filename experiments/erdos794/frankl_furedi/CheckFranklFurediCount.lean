import ErdosSwarm

/-! # Checking the exact Frankl–Füredi edge count for Erdős Problem 794

`ErdosSwarm.Erdos794FranklFurediCount` shows that the injection used by `exists_blowup` is onto,
so the balanced blow-up of `ff6` has exactly `10 m³` edges. This fixture restates the three
module theorems, derives the `m = 2` case (`80` edges on `Fin 12`) and pins the axioms. -/

namespace ErdosSwarm.Erdos794

/- ## The three module theorems, restated -/

example : ∀ t ∈ ff6, ∃ i, t = ({ffA i, ffB i, ffC i} : Finset (Fin 6)) := exists_ff_eq

example (W : Type*) [Fintype W] [DecidableEq W] :
    (blowup (Prod.fst : Fin 6 × W → Fin 6)).card = 10 * Fintype.card W ^ 3 :=
  card_blowup_fst W

example (m : ℕ) :
    (blowup (fun v : Fin (6 * m) => (finProdFinEquiv.symm v).1)).card = 10 * m ^ 3 :=
  card_blowup_fin m

/- ## Instances -/

/-- The case `m = 2`: the blow-up on `Fin 12` has exactly `80 = 10 · 2³` edges. -/
example : (blowup (fun v : Fin (6 * 2) => (finProdFinEquiv.symm v).1)).card = 80 := by
  rw [card_blowup_fin]; norm_num

/-- The case `W = Fin 3` of the `Prod.fst` count: `270 = 10 · 3³` edges. -/
example : (blowup (Prod.fst : Fin 6 × Fin 3 → Fin 6)).card = 270 := by
  rw [card_blowup_fst, Fintype.card_fin]; norm_num

end ErdosSwarm.Erdos794

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos794.card_blowup_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos794.card_blowup_fin

/--
info: 'ErdosSwarm.Erdos794.card_blowup_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos794.card_blowup_fst
