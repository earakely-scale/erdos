import ErdosSwarm.Erdos105

/-!
# Erdős Problem 105, `variants.sub_four`: the claim fails with `|B| = |A| − 4`

FC's `Erdos105.erdos_105.variants.sub_four` asks whether disjoint `A, B ⊆ ℝ²` with
`|A| = |B| + 4`, `A` not collinear, always have a line through two points of `A` that misses
`B`. They do not. An exhaustive projective search (points of a small grid together with
directions, i.e. points at infinity) found this ten-point configuration:

* `A`: the four directions `(0,1), (1,-1), (1,0), (1,1)` at infinity, and the six points
  `(0,0), (0,1), (0,2), (1,1), (1,2), (1,3)`;
* `B`: the direction `(1,2)` at infinity, which covers the line at infinity, and the five points
  `(0,3), (1,0), (-1,1), (1/2,3/2), (2,2)`.

Each point of `B` covers seven or eight of the `45` pairs of `A`, and these sets of pairs
partition all `45`. Sending `(x : y : z) ↦ (x : y : 2x - 4y + 3z)`, scaling by `420` and
translating makes every point finite and integral, giving `A4` and `B4` below. The four
directions in `A` become the collinear points `(840,735), (910,770), (1050,840), (630,630)`, and
the direction `(1,2)` becomes `(770,700)` on the same line.

* `A4_cover`: every pair of `A4` has a point of `B4` with zero cross product (one `decide`).
* `sub_four`: the FC statement, taken by `type_of%`, from `not_forall_of_config 4` in
  `ErdosSwarm.Erdos105` with the non-collinear triple `(840,735), (910,770), (840,840)`.
-/

namespace ErdosSwarm.Erdos105

/-- Ten points of `A`; the first four are the images of the four directions at infinity. -/
def A4 : Finset (ℤ × ℤ) :=
  {(840, 735), (910, 770), (1050, 840), (630, 630), (840, 840), (840, 420), (840, 672),
    (1260, 1260), (700, 560), (780, 660)}

/-- Six points of `B`; `(770, 700)` is the image of the direction `(1,2)` at infinity. -/
def B4 : Finset (ℤ × ℤ) := {(770, 700), (840, 700), (924, 840), (980, 700), (735, 525), (0, 0)}

theorem A4_cover : ∀ p ∈ A4, ∀ q ∈ A4, p ≠ q → ∃ r ∈ B4, cross p q r = 0 := by
  decide +kernel

theorem sub_four : type_of% @_root_.Erdos105.erdos_105.variants.sub_four :=
  not_forall_of_config 4 A4 B4 (by decide +kernel) (by decide +kernel) (840, 735) (910, 770)
    (840, 840) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    A4_cover

end ErdosSwarm.Erdos105
