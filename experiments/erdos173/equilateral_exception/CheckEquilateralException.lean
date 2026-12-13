import ErdosSwarm

/-!
Fixture for Erdős #173, `variants.equilateral_exception`: alternating half-open horizontal strips
of width `√3/2` contain no monochromatic congruent copy of the unit equilateral triangle.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos173

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos173.erdos_173.variants.equilateral_exception :=
  ErdosSwarm.Results.erdos_173_variants_equilateral_exception

example : type_of% @_root_.Erdos173.erdos_173.variants.equilateral_exception :=
  ErdosSwarm.Erdos173.equilateral_exception

namespace Erdos173

open Affine
open scoped Congruent EuclideanGeometry

-- the FC statement, token for token (FC 173.lean:72-75, inside `namespace Erdos173`)
example : ∃ (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²),
    dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) ∧
    dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧
    ¬ HasMonochromaticCopy c T :=
  ErdosSwarm.Results.erdos_173_variants_equilateral_exception

end Erdos173

open scoped EuclideanGeometry

-- the triangle: `(0,0), (1,0), (1/2, √3/2)`, pairwise at distance `1`
example : T.points = ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, s]] := rfl
example : s = √3 / 2 := s_def
example : dist (T.points 0) (T.points 1) = 1 := dist_pts 0 1 (by decide)
example : dist (T.points 1) (T.points 2) = 1 := dist_pts 1 2 (by decide)
example : dist (T.points 2) (T.points 0) = 1 := dist_pts 2 0 (by decide)

-- the colouring is the parity of `⌊y / s⌋`: the strip `[0, s)` gets `0`, the strip `[s, 2s)` gets `1`
example (p : ℝ²) : colour p = if Even ⌊p 1 / s⌋ then 0 else 1 := rfl
example : colour !₂[0, 0] = 0 := by simp [colour, strip]
example : colour !₂[0, 1] = 1 := by
  have hs := s_pos
  have h1 : s ≤ 1 := by nlinarith [s_sq]
  have h2 := one_lt_two_mul_s
  have : strip !₂[0, 1] = 1 := by
    rw [strip, Int.floor_eq_iff]
    simp only [Int.cast_one]
    constructor
    · rw [le_div_iff₀ hs]
      simp
      linarith
    · rw [div_lt_iff₀ hs]
      simp
      linarith
  simp [colour, this]

-- the two impossibilities behind the proof, and the theorem for this colouring
example {u1 u2 v1 v2 : ℝ} (hu : u1 ^ 2 + u2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1)
    (huv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 = 1) (hu2 : s < u2) (hv2 : s < v2) : False :=
  not_two_steep hu hv huv hu2 hv2
example {a1 a2 b1 b2 : ℝ} (ha : a1 ^ 2 + a2 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 = 1)
    (hab : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = 1) (ha2 : |a2| < s) (hb2 : |b2| < s)
    (hab2 : |a2 - b2| < s) : False :=
  not_all_flat ha hb hab ha2 hb2 hab2
example : ¬ Erdos173.HasMonochromaticCopy colour T := not_hasMonochromaticCopy

/--
info: 'ErdosSwarm.Results.erdos_173_variants_equilateral_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_173_variants_equilateral_exception

/--
info: 'ErdosSwarm.Erdos173.not_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos173.not_mono
