import ErdosSwarm

/-!
# Check: Erdős #982, `erdos_982.variants.concyclic`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos982/CheckConcyclic.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos982.erdos_982.variants.concyclic :=
  ErdosSwarm.Results.erdos_982_variants_concyclic

-- The same statement, written out token for token as in FC 982.lean.
section Literal

open EuclideanGeometry

namespace Erdos982

example {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (c : ℝ²) (R : ℝ) (hR : ∀ j, dist (p j) c = R) (i : Fin n) :
    { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2 :=
  ErdosSwarm.Results.erdos_982_variants_concyclic p hp c R hR i

end Erdos982

end Literal

section Cases

-- `ℝ²` is notation scoped in `EuclideanGeometry`.
open EuclideanGeometry

-- `n = 3`: three distinct points on a circle; each has at least one distance to the others.
example (p : Fin 3 → ℝ²) (hp : Function.Injective p) (c : ℝ²) (R : ℝ)
    (hR : ∀ j, dist (p j) c = R) (i : Fin 3) :
    1 ≤ { d : ℝ | ∃ j : Fin 3, j ≠ i ∧ d = dist (p i) (p j) }.ncard :=
  ErdosSwarm.Erdos982.concyclic p hp c R hR i

-- `n = 7`: each of seven concyclic points has at least three distances to the others.
example (p : Fin 7 → ℝ²) (hp : Function.Injective p) (c : ℝ²) (R : ℝ)
    (hR : ∀ j, dist (p j) c = R) (i : Fin 7) :
    3 ≤ { d : ℝ | ∃ j : Fin 7, j ≠ i ∧ d = dist (p i) (p j) }.ncard :=
  ErdosSwarm.Erdos982.concyclic p hp c R hR i

-- The fibre bound: at most two other points at a given distance from `p i`.
example {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p) (c : ℝ²) (R : ℝ)
    (hR : ∀ j, dist (p j) c = R) (i : Fin n) (d : ℝ) :
    ((Finset.univ.erase i).filter fun j => dist (p i) (p j) = d).card ≤ 2 :=
  ErdosSwarm.Erdos982.fiber_card_le_two p hp c R hR i d

end Cases

/--
info: 'ErdosSwarm.Results.erdos_982_variants_concyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_982_variants_concyclic
