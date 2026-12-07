import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Basic

/-!
# Three-distance profile equations for Erdős #91

In a triangle with two unit legs and squared base `s`, a point records its squared
distances to the center and the two ends of the legs. Each entry of the triple is
one of `1, x, y`. The index of the triple with label indices `i, j, k` is
`9 * i + 3 * j + k`, as in the certificate in
`experiments/erdos91/eight-three-distances/`.

The equations are defined over any commutative ring. Ring homomorphisms preserve
them, so evaluating a symbolic certificate gives the equations at real distances.
-/

namespace ErdosSwarm.Erdos91.ThreeDistance

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The three normalized squared distances, in digit order. -/
def label (x y : R) : Fin 3 → R := ![1, x, y]

/-- Decode the center, left and right anchor labels, with the center digit first. -/
def decode (x y : R) (i : Fin 27) : R × R × R :=
  (label x y ⟨i.val / 9, by omega⟩,
   label x y ⟨i.val / 3 % 3, Nat.mod_lt _ (by decide)⟩,
   label x y ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)

/-- Sum of the two doubled inner products with the unit legs. -/
def axisSum (p : R × R × R) : R := 2 + 2 * p.1 - p.2.1 - p.2.2

/-- Difference of the two doubled inner products with the unit legs. -/
def axisDiff (p : R × R × R) : R := p.2.2 - p.2.1

/-- The planar Gram equation for squared base `s` and squared length `e`. -/
def phi (s a b e : R) : R :=
  s * a ^ 2 + (4 - s) * b ^ 2 - 4 * s * (4 - s) * e

/-- The equation for a single profile. -/
def vertex (x y s : R) (i : Fin 27) : R :=
  let p := decode x y i
  phi s (axisSum p) (axisDiff p) p.1

/-- The equation for two profiles at a specified squared distance. -/
def pair (s e : R) (p q : R × R × R) : R :=
  phi s (axisSum p - axisSum q) (axisDiff p - axisDiff q) e

/-- Multiply the pair equations for the three possible squared distances. -/
def edge (x y s : R) (i j : Fin 27) : R :=
  let p := decode x y i
  let q := decode x y j
  pair s 1 p q * pair s x p q * pair s y p q

/-- Every vertex equation and every pair equation for distinct indices vanishes. -/
def Equations (x y s : R) (S : Finset (Fin 27)) : Prop :=
  (∀ i ∈ S, vertex x y s i = 0) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → edge x y s i j = 0

/-- A subset inherits its vertex and pair equations. -/
theorem Equations.mono {x y s : R} {S T : Finset (Fin 27)} (hST : S ⊆ T)
    (hT : Equations x y s T) : Equations x y s S :=
  ⟨fun i hi => hT.1 i (hST hi), fun i hi j hj => hT.2 i (hST hi) j (hST hj)⟩

private theorem map_label (f : R →+* R') (x y : R) (d : Fin 3) :
    f (label x y d) = label (f x) (f y) d := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [label]

/-- Evaluating a vertex polynomial commutes with any ring homomorphism. -/
theorem map_vertex (f : R →+* R') (x y s : R) (i : Fin 27) :
    f (vertex x y s i) = vertex (f x) (f y) (f s) i := by
  simp [vertex, phi, axisSum, axisDiff, decode, map_label, map_ofNat]

/-- Evaluating an edge polynomial commutes with any ring homomorphism. -/
theorem map_edge (f : R →+* R') (x y s : R) (i j : Fin 27) :
    f (edge x y s i j) = edge (f x) (f y) (f s) i j := by
  simp [edge, pair, phi, axisSum, axisDiff, decode, map_label, map_ofNat]

end ErdosSwarm.Erdos91.ThreeDistance
