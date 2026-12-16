import Mathlib
import FormalConjectures.ErdosProblems.«189»

/-!
# Erdős #189: a finite colouring of the plane with no colour class holding rectangles of all areas

FC `Erdos189.erdos_189` states that `Erdos189For` fails for rectangles: some finite colouring of
`ℝ²` has, for every colour, an area `A > 0` such that no rectangle of area `A` has all four
vertices in that colour. FC `erdos_189.variants.square` is the same statement for squares, and
it follows at once because every square is a rectangle.

Proof. Read a point `p` as the complex number `z = p 0 + i p 1`, and colour it by the pair
`(⌊8 Re z²⌋ mod 8, ⌊8 Im z²⌋ mod 8)`, 64 colours in all (`colouring`).

* Let `a b c d` be the vertices of a rectangle (in order). Consecutive sides are perpendicular and
  nonzero, so `d = a + c - b` (`parallelogram_coords`).
* For every parallelogram, `a² - b² + c² - d² = -2 (a - b) (c - b)` as complex numbers. Its
  modulus is `2 |a - b| |c - b|`, twice the area, so for area `1/4` the alternating sum
  `(X, Y)` of the values `z²` has `X² + Y² = 1/4`.
* If the four vertices share a colour, then `8X` and `8Y` are each within `2` of a multiple of
  `8`. With `X² ≤ 1/4` this forces `X² < 1/16` (`alt_sq_lt`), and likewise `Y² < 1/16`.
  So `X² + Y² < 1/8`, a contradiction.

Hence every colour class misses all rectangles of area `1/4`.
-/

namespace ErdosSwarm.Erdos189Rectangle

open EuclideanGeometry

/-- The real part of `z²`, where `z = p 0 + i p 1`. -/
noncomputable def sqRe (p : ℝ²) : ℝ := p 0 ^ 2 - p 1 ^ 2

/-- The imaginary part of `z²`, where `z = p 0 + i p 1`. -/
noncomputable def sqIm (p : ℝ²) : ℝ := 2 * p 0 * p 1

/-- One coordinate of the colour: `⌊8 x⌋ mod 8`. -/
noncomputable def digit (x : ℝ) : Fin 8 := ⟨(⌊8 * x⌋ % 8).toNat, by omega⟩

/-- The colouring: the pair of digits of `Re z²` and `Im z²`, 64 colours. -/
noncomputable def colouring (p : ℝ²) : Fin (8 * 8) :=
  finProdFinEquiv (digit (sqRe p), digit (sqIm p))

lemma floor_emod_eq_of_digit_eq {x y : ℝ} (h : digit x = digit y) :
    ⌊8 * x⌋ % 8 = ⌊8 * y⌋ % 8 := by
  have h' := congrArg Fin.val h
  simp only [digit] at h'
  omega

/-- If `x_a, x_b, x_c, x_d` have the same digit and `X = x_a - x_b + x_c - x_d` has `X² ≤ 1/4`,
then `X² < 1/16`: `8X` lies within `2` of a multiple `8N` of `8`, and `N ≠ 0` would give
`|X| > 3/4`. -/
lemma alt_sq_lt {xa xb xc xd : ℝ} (hab : digit xa = digit xb) (hcb : digit xc = digit xb)
    (hdb : digit xd = digit xb) (hX : (xa - xb + xc - xd) ^ 2 ≤ 1 / 4) :
    (xa - xb + xc - xd) ^ 2 < 1 / 16 := by
  have h1 := floor_emod_eq_of_digit_eq hab
  have h2 := floor_emod_eq_of_digit_eq hcb
  have h3 := floor_emod_eq_of_digit_eq hdb
  set ma := ⌊8 * xa⌋ with hma
  set mb := ⌊8 * xb⌋ with hmb
  set mc := ⌊8 * xc⌋ with hmc
  set md := ⌊8 * xd⌋ with hmd
  set N : ℤ := (ma - mb + mc - md) / 8 with hN
  have hm : ma - mb + mc - md = 8 * N := by omega
  have hmR : (ma : ℝ) - mb + mc - md = 8 * (N : ℝ) := by exact_mod_cast hm
  have la := Int.floor_le (8 * xa)
  have ua := Int.lt_floor_add_one (8 * xa)
  have lb := Int.floor_le (8 * xb)
  have ub := Int.lt_floor_add_one (8 * xb)
  have lc := Int.floor_le (8 * xc)
  have uc := Int.lt_floor_add_one (8 * xc)
  have ld := Int.floor_le (8 * xd)
  have ud := Int.lt_floor_add_one (8 * xd)
  rw [← hma] at la ua
  rw [← hmb] at lb ub
  rw [← hmc] at lc uc
  rw [← hmd] at ld ud
  have hlo : (N : ℝ) - 1 / 4 < xa - xb + xc - xd := by linarith
  have hhi : xa - xb + xc - xd < (N : ℝ) + 1 / 4 := by linarith
  rcases lt_trichotomy N 0 with hneg | hzero | hpos
  · have : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · rw [hzero, Int.cast_zero] at hlo hhi
    nlinarith
  · have : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    nlinarith

/-- The rectangle step in coordinates. With side vectors `u = b - a`, `g = c - b`, `e = d - c`:
if `u ⟂ g`, `g ⟂ e`, `e ⟂ (u + g + e)` (the side `d - a`), `g ≠ 0` and `e ≠ 0`, then `e = -u`.
Indeed `u` and `e` are both orthogonal to `g`, so they are parallel, and `e · u = -|e|²` then
gives `|e| = |u|` and `|e + u|² = 0`. -/
lemma parallelogram_coords {u0 u1 g0 g1 e0 e1 : ℝ} (hg : g0 ≠ 0 ∨ g1 ≠ 0)
    (he : e0 ≠ 0 ∨ e1 ≠ 0) (h1 : u0 * g0 + u1 * g1 = 0) (h2 : g0 * e0 + g1 * e1 = 0)
    (h3 : e0 * (u0 + g0 + e0) + e1 * (u1 + g1 + e1) = 0) : e0 = -u0 ∧ e1 = -u1 := by
  have hc : u0 * e1 - u1 * e0 = 0 := by
    rcases hg with hg | hg
    · have h : g0 * (u0 * e1 - u1 * e0) = 0 := by linear_combination e1 * h1 - u1 * h2
      exact (mul_eq_zero.mp h).resolve_left hg
    · have h : g1 * (u0 * e1 - u1 * e0) = 0 := by linear_combination (-e0) * h1 + u0 * h2
      exact (mul_eq_zero.mp h).resolve_left hg
  have hdot : e0 * u0 + e1 * u1 = -(e0 ^ 2 + e1 ^ 2) := by linear_combination h3 - h2
  have hE : 0 < e0 ^ 2 + e1 ^ 2 := by
    rcases he with he | he
    · have := mul_self_pos.mpr he
      nlinarith [sq_nonneg e1]
    · have := mul_self_pos.mpr he
      nlinarith [sq_nonneg e0]
  have hprod : (e0 ^ 2 + e1 ^ 2) * ((e0 ^ 2 + e1 ^ 2) - (u0 ^ 2 + u1 ^ 2)) = 0 := by
    linear_combination ((e0 ^ 2 + e1 ^ 2) - (e0 * u0 + e1 * u1)) * hdot
      - (u0 * e1 - u1 * e0) * hc
  have hnorm : e0 ^ 2 + e1 ^ 2 = u0 ^ 2 + u1 ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hE.ne')
  have hs : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = 0 := by linear_combination 2 * hdot - hnorm
  have hs0 : (e0 + u0) ^ 2 = 0 := by nlinarith [sq_nonneg (e0 + u0), sq_nonneg (e1 + u1)]
  have hs1 : (e1 + u1) ^ 2 = 0 := by nlinarith [sq_nonneg (e0 + u0), sq_nonneg (e1 + u1)]
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hs0
  have := pow_eq_zero_iff (two_ne_zero) |>.mp hs1
  constructor <;> linarith

lemma ne_coords {p q : ℝ²} (h : p ≠ q) : p 0 - q 0 ≠ 0 ∨ p 1 - q 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  apply h
  ext i
  fin_cases i
  · simpa [sub_eq_zero] using hc.1
  · simpa [sub_eq_zero] using hc.2

/-- FC `erdos_189`: no colour class of `colouring` contains a rectangle of area `1/4`, so the
rectangle form of `Erdos189For` fails. -/
theorem rectangle : type_of% @_root_.Erdos189.erdos_189 := by
  intro h
  obtain ⟨colour, hcol⟩ := h (8 * 8) (by norm_num) colouring
  obtain ⟨a, b, c, d, hsub, hconv, harea, hp1, hp2, hp3⟩ := hcol (1 / 4) (by norm_num)
  -- the four vertices share the colour `colour`
  have ha : colouring a = colour := hsub (by simp)
  have hb : colouring b = colour := hsub (by simp)
  have hc : colouring c = colour := hsub (by simp)
  have hd : colouring d = colour := hsub (by simp)
  have hdig : ∀ p q : ℝ², colouring p = colouring q →
      digit (sqRe p) = digit (sqRe q) ∧ digit (sqIm p) = digit (sqIm q) := by
    intro p q hpq
    exact Prod.ext_iff.mp (finProdFinEquiv.injective hpq)
  obtain ⟨hab1, hab2⟩ := hdig a b (ha.trans hb.symm)
  obtain ⟨hcb1, hcb2⟩ := hdig c b (hc.trans hb.symm)
  obtain ⟨hdb1, hdb2⟩ := hdig d b (hd.trans hb.symm)
  -- nondegeneracy from convexity
  have h012 := hconv (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)
  have h123 := hconv (show (1 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)
  change (∡ a b c).sign = 1 at h012
  change (∡ b c d).sign = 1 at h123
  have hcb : c ≠ b := right_ne_of_oangle_sign_eq_one h012
  have hdc : d ≠ c := right_ne_of_oangle_sign_eq_one h123
  -- perpendicular consecutive sides, in coordinates
  have i1 := hp1.inner_eq
    (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp) :
      a -ᵥ b ∈ line[ℝ, a, b].direction)
    (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp) :
      b -ᵥ c ∈ line[ℝ, b, c].direction)
  have i2 := hp2.inner_eq
    (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp) :
      b -ᵥ c ∈ line[ℝ, b, c].direction)
    (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp) :
      c -ᵥ d ∈ line[ℝ, c, d].direction)
  have i3 := hp3.inner_eq
    (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp) :
      c -ᵥ d ∈ line[ℝ, c, d].direction)
    (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp) :
      d -ᵥ a ∈ line[ℝ, d, a].direction)
  simp only [vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial] at i1 i2 i3
  -- the rectangle is a parallelogram: `d = a + c - b`
  obtain ⟨hd0, hd1⟩ := parallelogram_coords (u0 := b 0 - a 0) (u1 := b 1 - a 1)
    (ne_coords hcb) (ne_coords hdc)
    (by linear_combination i1) (by linear_combination i2) (by linear_combination -i3)
  -- the area condition
  change dist a b * dist b c = 1 / 4 at harea
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, ← Real.sqrt_mul (by positivity)] at harea
  simp only [Real.dist_eq, sq_abs] at harea
  have hS := Real.sq_sqrt
    (show 0 ≤ (∑ i, (a i - b i) ^ 2) * ∑ i, (b i - c i) ^ 2 by positivity)
  rw [harea] at hS
  simp only [Fin.sum_univ_two] at hS
  -- the alternating sum of `z²` has modulus `2 · (1/4)`
  have hXY : (sqRe a - sqRe b + sqRe c - sqRe d) ^ 2
      + (sqIm a - sqIm b + sqIm c - sqIm d) ^ 2 = 1 / 4 := by
    have hd0' : d 0 = a 0 + c 0 - b 0 := by linarith
    have hd1' : d 1 = a 1 + c 1 - b 1 := by linarith
    simp only [sqRe, sqIm]
    rw [hd0', hd1']
    linear_combination (-4) * hS
  have hX := alt_sq_lt hab1 hcb1 hdb1 (by nlinarith [sq_nonneg (sqIm a - sqIm b + sqIm c - sqIm d)])
  have hY := alt_sq_lt hab2 hcb2 hdb2 (by nlinarith [sq_nonneg (sqRe a - sqRe b + sqRe c - sqRe d)])
  linarith

/-- FC `erdos_189.variants.square`: a square is a rectangle, so this follows from `rectangle`. -/
theorem square : type_of% @_root_.Erdos189.erdos_189.variants.square := by
  intro h
  apply rectangle
  intro n hn col
  obtain ⟨colour, hcol⟩ := h n hn col
  refine ⟨colour, fun area harea => ?_⟩
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := hcol area harea
  exact ⟨a, b, c, d, h1, h2, h3, h4.1, h4.2.1, h4.2.2.1⟩

end ErdosSwarm.Erdos189Rectangle
