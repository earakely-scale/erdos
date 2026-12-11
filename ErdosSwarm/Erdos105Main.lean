import ErdosSwarm.Erdos105

/-!
# Erdős Problem 105: the claim fails with `|B| = |A| − 3`

FC's `Erdos105.erdos_105` asks whether disjoint `A, B ⊆ ℝ²` with `|A| = |B| + 3`, `A` not
collinear, always have a line through two points of `A` that misses `B`. It does not. A
hill-climbing search over subsets of a `6 × 6` grid found this projective configuration:

* `A = {(1,1), (1,3), (1,5), (3,3), (3,4), (3,5), (5,1), (5,3), (5,5)}`,
* `B = {(3,2), (7/3,11/3), (5,7), (1,7), (11/3,11/3)}` plus the horizontal point at infinity,
  which covers the rows `y = 1, 3, 5`.

Sending `(x : y : z) ↦ (x : y : z + x)` and scaling by `420` makes every point finite and
integral, giving `A3` and `B3` below (the point at infinity becomes `(420, 0)`).

* `A3_cover`: every pair of `A3` has a point of `B3` with zero cross product (one `decide`).
* `erdos_105`: the FC statement, taken by `type_of%`, from `not_forall_of_config 3` in
  `ErdosSwarm.Erdos105` with the non-collinear triple `(210,210), (210,630), (315,315)`.
-/

namespace ErdosSwarm.Erdos105

/-- Nine points of `A` (the image of the projective configuration above). -/
def A3 : Finset (ℤ × ℤ) :=
  {(210, 210), (210, 630), (210, 1050), (315, 315), (315, 420), (315, 525), (350, 70),
    (350, 210), (350, 350)}

/-- Six points of `B`; `(420, 0)` is the image of the horizontal point at infinity. -/
def B3 : Finset (ℤ × ℤ) := {(315, 210), (294, 462), (350, 490), (210, 1470), (420, 0), (330, 330)}

theorem A3_cover : ∀ p ∈ A3, ∀ q ∈ A3, p ≠ q → ∃ r ∈ B3, cross p q r = 0 := by
  decide +kernel

theorem erdos_105 : type_of% @_root_.Erdos105.erdos_105 :=
  not_forall_of_config 3 A3 B3 (by decide +kernel) (by decide +kernel) (210, 210) (210, 630)
    (315, 315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    A3_cover

end ErdosSwarm.Erdos105
