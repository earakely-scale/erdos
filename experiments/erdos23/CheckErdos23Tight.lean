import ErdosSwarm

/-!
# Fixture for Erdős #23 `variants.n5_tight`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks
the witness: the blow-up of `C₅` is `10`-regular with `125` edges, the colouring by class parity
(classes `0, 2, 4` get colour `0`) has exactly `25` monochromatic triples, so `mono_card` is
sharp, and `g` and `cycle_bound` agree with that colouring.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos23.erdos_23.variants.n5_tight :=
  ErdosSwarm.Results.erdos_23_variants_n5_tight

-- The literal FC statement (FC 23.lean:92-95, `open SimpleGraph BigOperators`,
-- `namespace Erdos23`, `open scoped Classical in`).

open SimpleGraph BigOperators

namespace Erdos23

open scoped Classical in
example :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card :=
  ErdosSwarm.Erdos23.n5_tight

open scoped Classical in
example :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card :=
  ErdosSwarm.Results.erdos_23_variants_n5_tight

end Erdos23

namespace ErdosSwarm.Erdos23

open Finset

/-- Vertices `0` and `1` (classes `0` and `1`) are adjacent; `0` and `2` are not. -/
example : blowup.Adj 0 1 ∧ ¬ blowup.Adj 0 2 ∧ blowup.Adj 4 5 := by decide

/-- The blow-up is `10`-regular. -/
example : ∀ u : Fin 25, blowup.degree u = 10 := by decide +kernel

/-- The blow-up has `125` edges. -/
example : blowup.edgeFinset.card = 125 := by decide +kernel

/-- `v 4 3 = 19` and the edge `(4, 3, 2)` joins `19` to `v 0 2 = 10`. -/
example : v 4 3 = 19 ∧ edge (4, 3, 2) = s(19, 10) := by decide

/-- The class-parity colouring (`0` on classes `0, 2, 4`) has exactly `25` monochromatic
triples, all between classes `4` and `0`. -/
example : #{t : Fin 5 × Fin 5 × Fin 5 |
    (fun x : Fin 25 => if x.val % 5 % 2 = 0 then (0 : Fin 2) else 1) (v t.1 t.2.1) =
      (fun x : Fin 25 => if x.val % 5 % 2 = 0 then (0 : Fin 2) else 1)
        (v (t.1 + 1) t.2.2)} = 25 := by
  decide +kernel

/-- `mono_card` applied to that colouring. -/
example : 25 ≤ #{t : Fin 5 × Fin 5 × Fin 5 |
    (fun x : Fin 25 => if x.val % 5 % 2 = 0 then (0 : Fin 2) else 1) (v t.1 t.2.1) =
      (fun x : Fin 25 => if x.val % 5 % 2 = 0 then (0 : Fin 2) else 1)
        (v (t.1 + 1) t.2.2)} :=
  mono_card fun x : Fin 25 => if x.val % 5 % 2 = 0 then (0 : Fin 2) else 1

/-- With `x = (5, 0, 5, 0, 5)` the cycle bound is attained: `0 + 0 + 0 + 0 + 25`. -/
example : g 5 0 + g 0 5 + g 5 0 + g 0 5 + g 5 5 = 25 := by decide

example : 25 ≤ g 5 0 + g 0 5 + g 5 0 + g 0 5 + g 5 5 :=
  cycle_bound le_rfl (by norm_num) le_rfl (by norm_num) le_rfl

end ErdosSwarm.Erdos23

/-- info: 'ErdosSwarm.Erdos23.cliqueFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos23.cliqueFree

/-- info: 'ErdosSwarm.Erdos23.mono_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos23.mono_card

/-- info: 'ErdosSwarm.Erdos23.n5_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos23.n5_tight

/-- info: 'ErdosSwarm.Results.erdos_23_variants_n5_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_23_variants_n5_tight
