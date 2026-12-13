import FormalConjectures.ErdosProblems.«173»

/-!
# Erdős Problem 173: an equilateral triangle with no monochromatic copy

Formal Conjectures states `erdos_173.variants.equilateral_exception`: some 2-colouring of the
plane has no monochromatic congruent copy of some equilateral triangle.

Colour `p` by the parity of its strip index `⌊p_y / s⌋`, `s = √3 / 2` (alternating half-open
horizontal strips of width `s`), and take the unit equilateral triangle `(0,0), (1,0), (1/2, s)`.
Let three points at pairwise distance `1` have strip indices `k₀, k₁, k₂` of equal parity.
Since `|Δy| ≤ 1 < 2s`, any two indices differ by `0` or `±2`.
* All indices are equal: then every `|Δy| < s`, so every `|Δx| > 1/2`, while `|Δx| ≤ 1`. Two of
  the three `x`-differences `a₁, b₁, a₁ - b₁` cannot all have size in `(1/2, 1]`
  (`not_all_flat`).
* Otherwise one vertex is two strips above (or below) both others. The edge vectors `u, v` from
  it have `u_y, v_y > s` (after a sign change), so `|u_x|, |v_x| < 1/2` and
  `u · v > -1/4 + 3/4 = 1/2`, contradicting `u · v = 1/2` (`not_two_steep`).
-/

namespace ErdosSwarm.Erdos173

open EuclideanGeometry Affine

noncomputable section

/-- The strip width `s = √3 / 2`. -/
irreducible_def s : ℝ := √3 / 2

lemma s_pos : 0 < s := by rw [s_def]; positivity

lemma s_sq : s ^ 2 = 3 / 4 := by
  rw [s_def, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma one_lt_two_mul_s : 1 < 2 * s := by nlinarith [s_pos, s_sq]

/-- Two unit edges from a common vertex, both rising by more than `s`, cannot make a unit
third side. -/
lemma not_two_steep {u1 u2 v1 v2 : ℝ} (hu : u1 ^ 2 + u2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1)
    (huv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 = 1) (hu2 : s < u2) (hv2 : s < v2) : False := by
  have hs := s_pos
  have hs2 := s_sq
  have hu2' : s ^ 2 < u2 ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hu2) (show 0 < u2 + s by linarith)]
  have hv2' : s ^ 2 < v2 ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hv2) (show 0 < v2 + s by linarith)]
  have h1 : u1 ^ 2 < 1 / 4 := by linarith
  have h2 : v1 ^ 2 < 1 / 4 := by linarith
  have h3 : u1 * v1 + u2 * v2 = 1 / 2 := by linear_combination (hu + hv - huv) / 2
  have h4 : s ^ 2 < u2 * v2 := by
    nlinarith [mul_pos (sub_pos.2 hu2) (sub_pos.2 hv2), mul_pos hs (sub_pos.2 hu2),
      mul_pos hs (sub_pos.2 hv2)]
  nlinarith [sq_nonneg (u1 + v1)]

/-- A unit equilateral triangle cannot have all three `|Δy| < s`. -/
lemma not_all_flat {a1 a2 b1 b2 : ℝ} (ha : a1 ^ 2 + a2 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 = 1)
    (hab : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = 1) (ha2 : |a2| < s) (hb2 : |b2| < s)
    (hab2 : |a2 - b2| < s) : False := by
  have hs := s_pos
  have hs2 := s_sq
  have sq_lt : ∀ t : ℝ, |t| < s → t ^ 2 < 3 / 4 := fun t ht => by
    rw [← hs2, ← sq_abs]
    exact pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num)
  have h1 : 1 / 4 < a1 ^ 2 := by linarith [sq_lt _ ha2]
  have h2 : 1 / 4 < b1 ^ 2 := by linarith [sq_lt _ hb2]
  have h3 : 1 / 4 < (a1 - b1) ^ 2 := by linarith [sq_lt _ hab2]
  have h1' : a1 ^ 2 ≤ 1 := by linarith [sq_nonneg a2]
  have h2' : b1 ^ 2 ≤ 1 := by linarith [sq_nonneg b2]
  have h3' : (a1 - b1) ^ 2 ≤ 1 := by linarith [sq_nonneg (a2 - b2)]
  have big : ∀ t : ℝ, 1 / 4 < t ^ 2 → t ^ 2 ≤ 1 →
      (1 / 2 < t ∧ t ≤ 1) ∨ (-1 ≤ t ∧ t < -1 / 2) := fun t ht ht' => by
    rcases le_or_gt 0 t with h | h
    · left
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_nonneg h (show 0 ≤ 1 / 2 - t by linarith)]
      · by_contra hc
        push Not at hc
        nlinarith [mul_pos (show 0 < t - 1 by linarith) (show 0 < t + 1 by linarith)]
    · right
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_pos (show 0 < -1 - t by linarith) (show 0 < 1 - t by linarith)]
      · by_contra hc
        push Not at hc
        nlinarith [mul_nonneg (show 0 ≤ -t by linarith) (show 0 ≤ t + 1 / 2 by linarith)]
  rcases big a1 h1 h1' with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases big b1 h2 h2' with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
  · nlinarith [mul_pos (show 0 < 1 / 2 - (a1 - b1) by linarith)
      (show 0 < a1 - b1 + 1 / 2 by linarith)]
  · nlinarith [mul_pos (show 0 < a1 - b1 - 1 by linarith) (show 0 < a1 - b1 + 1 by linarith)]
  · nlinarith [mul_pos (show 0 < b1 - a1 - 1 by linarith) (show 0 < b1 - a1 + 1 by linarith)]
  · nlinarith [mul_pos (show 0 < 1 / 2 - (a1 - b1) by linarith)
      (show 0 < a1 - b1 + 1 / 2 by linarith)]

/-- `dist p q = 1` in coordinates. -/
lemma dist_eq_one_iff (p q : ℝ²) : dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Real.sqrt_eq_one]

/-- The strip index `⌊p_y / s⌋`. -/
def strip (p : ℝ²) : ℤ := ⌊p 1 / s⌋

/-- Alternating half-open strips of width `s`. -/
def colour (p : ℝ²) : Fin 2 := if Even (strip p) then 0 else 1

lemma strip_spec (p : ℝ²) : (strip p : ℝ) * s ≤ p 1 ∧ p 1 < (strip p + 1) * s := by
  have h1 := Int.floor_le (p 1 / s)
  have h2 := Int.lt_floor_add_one (p 1 / s)
  exact ⟨(le_div_iff₀ s_pos).1 h1, (div_lt_iff₀ s_pos).1 h2⟩

/-- Strip indices of two points at distance `1`. -/
lemma strip_pair {p q : ℝ²} (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1) :
    strip p ≤ strip q + 2 ∧ (strip p = strip q → |p 1 - q 1| < s) ∧
      (strip p = strip q + 2 → s < p 1 - q 1) := by
  obtain ⟨hp1, hp2⟩ := strip_spec p
  obtain ⟨hq1, hq2⟩ := strip_spec q
  have hs := s_pos
  have h2s := one_lt_two_mul_s
  have hy : p 1 - q 1 ≤ 1 := by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1 - 1)]
  refine ⟨?_, fun he => ?_, fun he => ?_⟩
  · by_contra hc
    push Not at hc
    have : ((strip q : ℤ) : ℝ) + 3 ≤ (strip p : ℝ) := by
      exact_mod_cast (show strip q + 3 ≤ strip p by omega)
    nlinarith
  · rw [he] at hp1 hp2
    rw [abs_lt]
    constructor <;> nlinarith
  · have : (strip p : ℝ) = strip q + 2 := by exact_mod_cast he
    rw [this] at hp1
    nlinarith

/-- Three points at pairwise distance `1` do not all get the same colour. -/
theorem not_mono {P : Fin 3 → ℝ²} (hd : ∀ i j, i ≠ j → dist (P i) (P j) = 1)
    (hc : ∀ i j, colour (P i) = colour (P j)) : False := by
  have hsq : ∀ i j, i ≠ j → (P i 0 - P j 0) ^ 2 + (P i 1 - P j 1) ^ 2 = 1 :=
    fun i j h => (dist_eq_one_iff _ _).1 (hd i j h)
  have hpar : ∀ i j, strip (P i) % 2 = strip (P j) % 2 := by
    intro i j
    have h := hc i j
    unfold colour at h
    rcases Int.emod_two_eq_zero_or_one (strip (P i)) with hi | hi <;>
      rcases Int.emod_two_eq_zero_or_one (strip (P j)) with hj | hj
    · rw [hi, hj]
    · simp [Int.even_iff, hi, hj] at h
    · simp [Int.even_iff, hi, hj] at h
    · rw [hi, hj]
  -- the two contradictions, for any labelling `i, j, l` of the vertices
  have top : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      strip (P i) = strip (P j) + 2 → strip (P i) = strip (P l) + 2 → False := by
    intro i j l hij hil hjl h1 h2
    exact not_two_steep (u1 := P i 0 - P j 0) (v1 := P i 0 - P l 0) (hsq i j hij) (hsq i l hil)
      (by rw [← hsq l j (Ne.symm hjl)]; ring) ((strip_pair (hsq i j hij)).2.2 h1)
      ((strip_pair (hsq i l hil)).2.2 h2)
  have bot : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      strip (P j) = strip (P i) + 2 → strip (P l) = strip (P i) + 2 → False := by
    intro i j l hij hil hjl h1 h2
    exact not_two_steep (u1 := P j 0 - P i 0) (v1 := P l 0 - P i 0) (hsq j i (Ne.symm hij))
      (hsq l i (Ne.symm hil)) (by rw [← hsq j l hjl]; ring)
      ((strip_pair (hsq j i (Ne.symm hij))).2.2 h1) ((strip_pair (hsq l i (Ne.symm hil))).2.2 h2)
  have flat : strip (P 0) = strip (P 1) → strip (P 0) = strip (P 2) → False := by
    intro h1 h2
    exact not_all_flat (a1 := P 0 0 - P 1 0) (b1 := P 0 0 - P 2 0) (hsq 0 1 (by decide))
      (hsq 0 2 (by decide)) (by rw [← hsq 2 1 (by decide)]; ring)
      ((strip_pair (hsq 0 1 (by decide))).2.1 h1) ((strip_pair (hsq 0 2 (by decide))).2.1 h2)
      (by
        have := (strip_pair (hsq 2 1 (by decide))).2.1 (h2.symm.trans h1)
        convert this using 2
        ring)
  have b01 := (strip_pair (hsq 0 1 (by decide))).1
  have b10 := (strip_pair (hsq 1 0 (by decide))).1
  have b02 := (strip_pair (hsq 0 2 (by decide))).1
  have b20 := (strip_pair (hsq 2 0 (by decide))).1
  have b12 := (strip_pair (hsq 1 2 (by decide))).1
  have b21 := (strip_pair (hsq 2 1 (by decide))).1
  have p01 := hpar 0 1
  have p02 := hpar 0 2
  have : (strip (P 0) = strip (P 1) ∧ strip (P 0) = strip (P 2)) ∨
      (strip (P 0) = strip (P 1) + 2 ∧ strip (P 0) = strip (P 2) + 2) ∨
      (strip (P 1) = strip (P 0) + 2 ∧ strip (P 1) = strip (P 2) + 2) ∨
      (strip (P 2) = strip (P 0) + 2 ∧ strip (P 2) = strip (P 1) + 2) ∨
      (strip (P 1) = strip (P 0) + 2 ∧ strip (P 2) = strip (P 0) + 2) ∨
      (strip (P 0) = strip (P 1) + 2 ∧ strip (P 2) = strip (P 1) + 2) ∨
      (strip (P 0) = strip (P 2) + 2 ∧ strip (P 1) = strip (P 2) + 2) := by
    omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact flat h1 h2
  · exact top 0 1 2 (by decide) (by decide) (by decide) h1 h2
  · exact top 1 0 2 (by decide) (by decide) (by decide) h1 h2
  · exact top 2 0 1 (by decide) (by decide) (by decide) h1 h2
  · exact bot 0 1 2 (by decide) (by decide) (by decide) h1 h2
  · exact bot 1 0 2 (by decide) (by decide) (by decide) h1 h2
  · exact bot 2 0 1 (by decide) (by decide) (by decide) h1 h2

/-- Three points at pairwise distance `1` are affinely independent: collinear points would
have one between the others, giving `1 + 1 = 1`. -/
lemma affineIndependent_of_dist {p q r : ℝ²} (h1 : dist p q = 1) (h2 : dist q r = 1)
    (h3 : dist r p = 1) : AffineIndependent ℝ ![p, q, r] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have := dist_comm p q
  have := dist_comm q r
  have := dist_comm r p
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · linarith [h.dist_add_dist]
  · linarith [h.dist_add_dist]
  · linarith [h.dist_add_dist]

/-- The vertices `(0,0), (1,0), (1/2, s)`. -/
def pts : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, s]]

lemma dist_pts : ∀ i j, i ≠ j → dist (pts i) (pts j) = 1 := by
  have hs2 := s_sq
  intro i j hij
  rw [dist_eq_one_iff]
  fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> nlinarith

/-- The unit equilateral triangle `(0,0), (1,0), (1/2, s)`. -/
def T : Triangle ℝ ℝ² :=
  ⟨pts, by
    have h := affineIndependent_of_dist (dist_pts 0 1 (by decide)) (dist_pts 1 2 (by decide))
      (dist_pts 2 0 (by decide))
    convert h using 1
    ext i : 1
    fin_cases i <;> rfl⟩

lemma T_points : T.points = pts := rfl

/-- The strip colouring has no monochromatic congruent copy of `T`. -/
theorem not_hasMonochromaticCopy : ¬ Erdos173.HasMonochromaticCopy colour T := by
  rintro ⟨T', hcong, i, hi⟩
  refine not_mono (P := T'.points) (fun a b hab => ?_) (fun a b => (hi a).trans (hi b).symm)
  rw [hcong.dist_eq a b, T_points, dist_pts a b hab]

/-- **Erdős #173, the equilateral exception** (FC `erdos_173.variants.equilateral_exception`):
alternating half-open horizontal strips of width `√3/2` contain no monochromatic congruent copy
of the unit equilateral triangle. -/
theorem equilateral_exception :
    type_of% @_root_.Erdos173.erdos_173.variants.equilateral_exception :=
  ⟨colour, T, by rw [T_points, dist_pts 0 1 (by decide), dist_pts 1 2 (by decide)],
    by rw [T_points, dist_pts 1 2 (by decide), dist_pts 2 0 (by decide)],
    not_hasMonochromaticCopy⟩

end

end ErdosSwarm.Erdos173
