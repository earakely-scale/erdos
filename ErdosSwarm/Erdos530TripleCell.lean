import Mathlib

/-!
# Erdős #530: the three-point cell ratio is at least `25/27`

Formula (1) and the lower bound in (3) of `experiments/erdos530/lower-beyond/NOTES.md`
("The cell and its three-point probability").

For a triple with reduced gaps `u, v` and an arc of width `h`, put `x = uh`, `y = vh`,
`s = {x}`, `t = {y}`. The probability `P` that the three phases land in the arc satisfies
`P/h³ = 1 + B/(xy(x+y))`, where `B = st(1−s−t)` if `s + t ≤ 1` and
`B = −(1−s)(1−t)(s+t−1)` otherwise. `tripleRatio x y` is this right-hand side.

* `fract_deficit_le`: for `s, t ∈ [0,1]` (the case `s + t > 1` is the one used),
  `(1−s)(1−t)(s+t−1) ≤ (2/27)·st(s+t)`. With `d = s + t`,
  `108·(RHS − LHS) = 108(d−1)² + 4st(27−25d) = (5d−6)²(3−d) + (25d−27)(s−t)²`,
  so the first form closes it when `25d ≤ 27` and the second when `25d > 27`.
* `triple_deficit_le`: the same bound with `x y (x+y)` on the right, since `0 ≤ {x} ≤ x` for
  `x > 0`.
* `tripleRatio_ge`: `25/27 ≤ tripleRatio x y` for all `x, y > 0`, i.e. `P ≥ (25/27)h³`.
* `tripleRatio_three_fifths`: equality at `x = y = 3/5` (the triple `0, 1, 2` with `h = 3/5`).
-/

namespace ErdosSwarm.Erdos530TripleCell

/-- The right-hand side of formula (1): `P/h³` for the triple cell with `x = uh`, `y = vh`. -/
noncomputable def tripleRatio (x y : ℝ) : ℝ :=
  1 + (if Int.fract x + Int.fract y ≤ 1 then
        Int.fract x * Int.fract y * (1 - Int.fract x - Int.fract y)
      else -((1 - Int.fract x) * (1 - Int.fract y) * (Int.fract x + Int.fract y - 1))) /
    (x * y * (x + y))

/-- The deficit bound on the fractional parts: for `s, t ∈ [0,1]` and `d = s + t`,
`(1−s)(1−t)(d−1) ≤ (2/27)·st·d`. Here `108·(RHS − LHS) = 108(d−1)² + 4st(27−25d)`, which
also equals `(5d−6)²(3−d) + (25d−27)(s−t)²`. (It is only needed for `d > 1`; for `d ≤ 1` the
left side is `≤ 0`.) -/
theorem fract_deficit_le {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - s) * (1 - t) * (s + t - 1) ≤ 2 / 27 * (s * t * (s + t)) := by
  rcases le_or_gt (25 * (s + t)) 27 with hd | hd
  · nlinarith [mul_nonneg (mul_nonneg hs0 ht0) (by linarith : (0 : ℝ) ≤ 27 - 25 * (s + t)),
      sq_nonneg (s + t - 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 25 * (s + t) - 27) (sq_nonneg (s - t)),
      mul_nonneg (sq_nonneg (5 * (s + t) - 6)) (by linarith : (0 : ℝ) ≤ 3 - (s + t))]

/-- For `x ≥ 0` the fractional part is at most `x`. -/
theorem fract_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Int.fract x ≤ x := by
  have h : (0 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
  rw [Int.fract]
  linarith

/-- The deficit in formula (1) is at most `(2/27)·xy(x+y)`. -/
theorem triple_deficit_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : 1 < Int.fract x + Int.fract y) :
    (1 - Int.fract x) * (1 - Int.fract y) * (Int.fract x + Int.fract y - 1) ≤
      2 / 27 * (x * y * (x + y)) := by
  -- `h1` names the deficit case `s + t > 1` of formula (1). The bound itself does not need it:
  -- for `s + t ≤ 1` the left side is `≤ 0`.
  have _ := h1
  have hs0 := Int.fract_nonneg x
  have ht0 := Int.fract_nonneg y
  have hsx := fract_le_self_of_nonneg hx.le
  have hty := fract_le_self_of_nonneg hy.le
  calc (1 - Int.fract x) * (1 - Int.fract y) * (Int.fract x + Int.fract y - 1)
      ≤ 2 / 27 * (Int.fract x * Int.fract y * (Int.fract x + Int.fract y)) :=
        fract_deficit_le hs0 (Int.fract_lt_one x).le ht0 (Int.fract_lt_one y).le
    _ ≤ 2 / 27 * (x * y * (x + y)) := by
        have hst : Int.fract x * Int.fract y ≤ x * y := mul_le_mul hsx hty ht0 hx.le
        have hsum : Int.fract x + Int.fract y ≤ x + y := add_le_add hsx hty
        have hprod : Int.fract x * Int.fract y * (Int.fract x + Int.fract y) ≤
            x * y * (x + y) :=
          mul_le_mul hst hsum (add_nonneg hs0 ht0) (mul_nonneg hx.le hy.le)
        linarith

/-- Formula (3), lower half: `P ≥ (25/27)h³`, i.e. `25/27 ≤ tripleRatio x y` for `x, y > 0`. -/
theorem tripleRatio_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 25 / 27 ≤ tripleRatio x y := by
  have hden : 0 < x * y * (x + y) := by positivity
  have hs0 := Int.fract_nonneg x
  have ht0 := Int.fract_nonneg y
  unfold tripleRatio
  split_ifs with h
  · have hnum : 0 ≤ Int.fract x * Int.fract y * (1 - Int.fract x - Int.fract y) :=
      mul_nonneg (mul_nonneg hs0 ht0) (by linarith)
    have := div_nonneg hnum hden.le
    linarith
  · have hdef := triple_deficit_le hx hy (lt_of_not_ge h)
    have hq : (1 - Int.fract x) * (1 - Int.fract y) * (Int.fract x + Int.fract y - 1) /
        (x * y * (x + y)) ≤ 2 / 27 := by
      rw [div_le_iff₀ hden]
      linarith
    rw [neg_div]
    linarith

/-- Equality in formula (3) at `x = y = 3/5`. -/
theorem tripleRatio_three_fifths : tripleRatio (3 / 5) (3 / 5) = 25 / 27 := by
  have h : Int.fract (3 / 5 : ℝ) = 3 / 5 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [tripleRatio, h, if_neg (by norm_num)]
  norm_num

end ErdosSwarm.Erdos530TripleCell
