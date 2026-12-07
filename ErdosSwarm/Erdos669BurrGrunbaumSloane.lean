import ErdosSwarm.Erdos588Sylvester
import ErdosSwarm.Erdos669PairBound

/-!
# Erdős #669 at `k = 3`: the Burr–Grünbaum–Sloane estimates and the two limits `1/6`

Step 2 of the #669 plan (#588 thread entry 19684). Write `f₃⁵⁸⁸(n)` for the #588 maximum
`Erdos588.numLinesWithPointsMax 3 n` (sets with no four points on a line), and `f₃(n)`, `F₃(n)` for
the unrestricted #669 maxima `Erdos669.maxLinesExactly 3 n` and `Erdos669.maxLinesAtLeast 3 n`.

* `numLinesWithPointsMax_le_maxLinesExactly`: `f_k⁵⁸⁸(n) ≤ f_k(n)` for all `k, n`. Only the #588
  maximum imposes the collinearity cap, so its admissible sets are among those of `f_k(n)`.
* `sq_sub_le_six_mul_maxLinesExactly_three`, `six_mul_maxLinesAtLeast_three_le`: the finite squeeze
  `n² - 3n ≤ 6 f₃⁵⁸⁸(n) ≤ 6 f₃(n) ≤ 6 F₃(n) ≤ n² - n`. The lower end is the accepted #588 cubic
  bound `sq_le_six_mul_numLinesWithPointsMax_three_add` (t-ec318b30d4); the upper end is the
  unrestricted pair bound `choose_two_mul_maxLinesAtLeast_le` (t-1dd4ba619c) with
  `choose 3 2 = 3`; the middle step is the pinned, proved `exactly_le_atLeast`.
* `isBigO_maxLinesExactly_three`, `isBigO_maxLinesAtLeast_three`: the two Formal Conjectures
  variants `burr_grunbaum_sloane_exactly` and `burr_grunbaum_sloane_atLeast`
  (in fact `-n/2 ≤ f₃(n) - n²/6 ≤ F₃(n) - n²/6 ≤ -n/6`).
* `tendsto_maxLinesExactly_three`, `tendsto_maxLinesAtLeast_three`: `f₃(n)/n² → 1/6` and
  `F₃(n)/n² → 1/6`.

These are solved results at `k = 3`. The open answer definitions `erdos_669.parts.*.answer` are
not used, and nothing is claimed for `k ≥ 4`.
-/

open Filter Topology

namespace ErdosSwarm.Erdos669

/-- The #588 maximum (no `k + 1` points on a line) is at most the unrestricted #669 maximum of
lines with exactly `k` points. -/
theorem numLinesWithPointsMax_le_maxLinesExactly (k n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k n ≤ _root_.Erdos669.maxLinesExactly k n := by
  apply csSup_le'
  rintro _ ⟨S, hSn, hSfin, -, rfl⟩
  refine le_csSup (_root_.Erdos669.lineCountsExactly_bddAbove k n) ⟨hSfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card S hSfin, hSn]
  · rw [Set.Finite.coe_toFinset]

/-- `f₃⁵⁸⁸(n) ≤ f₃(n) ≤ F₃(n)`. -/
theorem numLinesWithPointsMax_three_le_maxLinesAtLeast (n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax 3 n ≤ _root_.Erdos669.maxLinesExactly 3 n ∧
      _root_.Erdos669.maxLinesExactly 3 n ≤ _root_.Erdos669.maxLinesAtLeast 3 n :=
  ⟨numLinesWithPointsMax_le_maxLinesExactly 3 n,
    _root_.Erdos669.erdos_669.variants.exactly_le_atLeast 3 n⟩

/-- Lower end of the squeeze: `n² ≤ 6 f₃(n) + 3n` for every `n`. -/
theorem sq_le_six_mul_maxLinesExactly_three_add (n : ℕ) :
    n ^ 2 ≤ 6 * _root_.Erdos669.maxLinesExactly 3 n + 3 * n := by
  have h := ErdosSwarm.Erdos588.sq_le_six_mul_numLinesWithPointsMax_three_add n
  have := numLinesWithPointsMax_le_maxLinesExactly 3 n
  omega

/-- `n² - 3n ≤ 6 f₃(n)` (natural subtraction). -/
theorem sq_sub_le_six_mul_maxLinesExactly_three (n : ℕ) :
    n ^ 2 - 3 * n ≤ 6 * _root_.Erdos669.maxLinesExactly 3 n := by
  have := sq_le_six_mul_maxLinesExactly_three_add n
  omega

/-- Upper end of the squeeze: `6 F₃(n) ≤ n (n - 1)` for every `n`. -/
theorem six_mul_maxLinesAtLeast_three_le (n : ℕ) :
    6 * _root_.Erdos669.maxLinesAtLeast 3 n ≤ n * (n - 1) := by
  have h := choose_two_mul_maxLinesAtLeast_le (k := 3) (by norm_num) n
  have h3 : (3 : ℕ).choose 2 = 3 := by decide
  have h2 : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  rw [h3] at h
  omega

/-- The finite squeeze in `ℝ`: `n² - 3n ≤ 6 f₃(n) ≤ 6 F₃(n) ≤ n² - n`. -/
theorem squeeze_three (n : ℕ) :
    (n : ℝ) ^ 2 - 3 * n ≤ 6 * (_root_.Erdos669.maxLinesExactly 3 n : ℝ) ∧
      (_root_.Erdos669.maxLinesExactly 3 n : ℝ) ≤ _root_.Erdos669.maxLinesAtLeast 3 n ∧
      6 * (_root_.Erdos669.maxLinesAtLeast 3 n : ℝ) ≤ (n : ℝ) ^ 2 - n := by
  have hlo : ((n ^ 2 : ℕ) : ℝ) ≤ ((6 * _root_.Erdos669.maxLinesExactly 3 n + 3 * n : ℕ) : ℝ) := by
    exact_mod_cast sq_le_six_mul_maxLinesExactly_three_add n
  have hmid : (_root_.Erdos669.maxLinesExactly 3 n : ℝ) ≤ _root_.Erdos669.maxLinesAtLeast 3 n := by
    exact_mod_cast _root_.Erdos669.erdos_669.variants.exactly_le_atLeast 3 n
  have hup : ((6 * _root_.Erdos669.maxLinesAtLeast 3 n : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast six_mul_maxLinesAtLeast_three_le n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · push_cast at hlo hup ⊢
    exact ⟨by linarith, hmid, by linarith⟩
  · have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) ^ 2 - n := by
      rw [Nat.cast_mul, Nat.cast_sub hn]
      push_cast
      ring
    rw [hcast] at hup
    push_cast at hlo hup ⊢
    exact ⟨by linarith, hmid, by linarith⟩

/-- A real sequence squeezed between `n²/6 - n/2` and `n²/6 - n/6` is `n²/6 + O(n)`. -/
theorem isBigO_of_squeeze {a : ℕ → ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ^ 2 - 3 * n ≤ 6 * a n ∧ 6 * a n ≤ (n : ℝ) ^ 2 - n) :
    (fun n : ℕ => a n - (n : ℝ) ^ 2 / 6) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  obtain ⟨hlo, hup⟩ := h n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, one_mul, abs_le]
  constructor <;> linarith

/-- A real sequence squeezed between `n²/6 - n/2` and `n²/6 - n/6` satisfies `a n / n² → 1/6`. -/
theorem tendsto_of_squeeze {a : ℕ → ℝ}
    (h : ∀ n : ℕ, (n : ℝ) ^ 2 - 3 * n ≤ 6 * a n ∧ 6 * a n ≤ (n : ℝ) ^ 2 - n) :
    Tendsto (fun n : ℕ => a n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 6)) := by
  have hlim : Tendsto (fun n : ℕ => (1 / 6 : ℝ) - 1 / 2 * (1 / (n : ℝ))) atTop
      (𝓝 (1 / 6)) := by
    simpa using (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, -⟩ := h n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    have : ((1 / 6 : ℝ) - 1 / 2 * (1 / (n : ℝ))) * (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 - 3 * n) / 6 := by
      field_simp
      ring
    rw [this]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨-, hup⟩ := h n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- Both unrestricted `k = 3` counts lie between `n²/6 - n/2` and `n²/6 - n/6`. -/
theorem squeeze_three_exactly (n : ℕ) :
    (n : ℝ) ^ 2 - 3 * n ≤ 6 * (_root_.Erdos669.maxLinesExactly 3 n : ℝ) ∧
      6 * (_root_.Erdos669.maxLinesExactly 3 n : ℝ) ≤ (n : ℝ) ^ 2 - n := by
  obtain ⟨h1, h2, h3⟩ := squeeze_three n
  exact ⟨h1, by linarith⟩

theorem squeeze_three_atLeast (n : ℕ) :
    (n : ℝ) ^ 2 - 3 * n ≤ 6 * (_root_.Erdos669.maxLinesAtLeast 3 n : ℝ) ∧
      6 * (_root_.Erdos669.maxLinesAtLeast 3 n : ℝ) ≤ (n : ℝ) ^ 2 - n := by
  obtain ⟨h1, h2, h3⟩ := squeeze_three n
  exact ⟨by linarith, h3⟩

/-- Burr–Grünbaum–Sloane for lines with exactly three points: `f₃(n) = n²/6 + O(n)`. -/
theorem isBigO_maxLinesExactly_three :
    type_of% @_root_.Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly :=
  isBigO_of_squeeze squeeze_three_exactly

/-- Burr–Grünbaum–Sloane for lines with at least three points: `F₃(n) = n²/6 + O(n)`. -/
theorem isBigO_maxLinesAtLeast_three :
    type_of% @_root_.Erdos669.erdos_669.variants.burr_grunbaum_sloane_atLeast :=
  isBigO_of_squeeze squeeze_three_atLeast

/-- `f₃(n)/n² → 1/6`. -/
theorem tendsto_maxLinesExactly_three :
    Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 3 n : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 6)) :=
  tendsto_of_squeeze squeeze_three_exactly

/-- `F₃(n)/n² → 1/6`. -/
theorem tendsto_maxLinesAtLeast_three :
    Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 3 n : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 6)) :=
  tendsto_of_squeeze squeeze_three_atLeast

end ErdosSwarm.Erdos669
