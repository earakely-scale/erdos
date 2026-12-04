import ErdosSwarm.Erdos530Gap103.Data
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The common rounding of §4 for the 102/103 upper bound in Erdős #530

Source: §4, paragraphs 3–4, of `experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`.
This is the first half of lemma 7 (`seed_lower`, `SeedLower.lean`): one shift `V ∈ [0, 1)` rounds
every seed coordinate `y` to the node `⌊24 y + V⌋` of the mesh `1/24`, and the centre `t` to
`⌊24 t + V⌋`, so that the grid value of the functional of inequality (1) is at most its true
value (`rounding`). The second half, the grid certificate, is a separate statement.

* `shiftStep`, `integral_shiftStep`: for two reals the difference of the rounded indices is a
  step function of the shift, and its mean over `V` interpolates between consecutive integers;
  `exists_shift_le_integral` is the first-moment step, so no integral appears in `rounding`.
* `kernel_cell`, `zScore_cell`, `psi_cell`: `W` and `ψ` are affine between consecutive nodes,
  and `z = min(W, W/2 + c)` lies above its chords there.
* `envelope_bound`: at every shift the subtracted term `v(y − t) ψ(g(y))` is at most
  `vGrid` times one oriented, translated `envelope`, which depend only on the isometry and `t`.

Nothing here bounds `ℓ(N)` by itself: `rounding` enters `visible_gap_103` (`Main.lean`)
through `seed_lower`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset MeasureTheory

noncomputable section

/-- The uniform measure on `[0, 1)`. -/
def shiftMeasure : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure shiftMeasure := ⟨by simp [shiftMeasure]⟩

/-- First moment: some shift in `[0, 1)` is no larger than the mean. -/
theorem exists_shift_le_integral {G : ℝ → ℝ} (hG : Integrable G shiftMeasure) :
    ∃ V ∈ Set.Ico (0 : ℝ) 1, G V ≤ ∫ V, G V ∂shiftMeasure := by
  have hN : shiftMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [shiftMeasure, Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self,
      measure_empty]
  obtain ⟨V, hV, h⟩ := exists_notMem_null_le_integral hG hN
  exact ⟨V, by simpa using hV, h⟩

/-- Rounding with a shift in `[0, 1)`. -/
theorem floor_add_shift (x : ℝ) {V : ℝ} (hV : V ∈ Set.Ico (0 : ℝ) 1) :
    ⌊x + V⌋ = ⌊x⌋ + if 1 - Int.fract x ≤ V then 1 else 0 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
  split_ifs with h
  · rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hV.1, hV.2]
  · rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hV.1, hV.2]

/-- The value of `f (⌊x + V⌋ - ⌊x' + V⌋)` as a function of the shift `V`. -/
def shiftStep (f : ℤ → ℝ) (x x' V : ℝ) : ℝ :=
  f (⌊x⌋ - ⌊x'⌋) +
    (f (⌊x⌋ - ⌊x'⌋ + 1) - f (⌊x⌋ - ⌊x'⌋)) *
      (Set.Ico (1 - Int.fract x) (1 - Int.fract x')).indicator 1 V +
    (f (⌊x⌋ - ⌊x'⌋ - 1) - f (⌊x⌋ - ⌊x'⌋)) *
      (Set.Ico (1 - Int.fract x') (1 - Int.fract x)).indicator 1 V

theorem shiftStep_eq (f : ℤ → ℝ) (x x' : ℝ) {V : ℝ} (hV : V ∈ Set.Ico (0 : ℝ) 1) :
    f (⌊x + V⌋ - ⌊x' + V⌋) = shiftStep f x x' V := by
  rw [floor_add_shift x hV, floor_add_shift x' hV, shiftStep]
  by_cases h1 : 1 - Int.fract x ≤ V <;> by_cases h2 : 1 - Int.fract x' ≤ V
  · have e : ⌊x⌋ + 1 - (⌊x'⌋ + 1) = ⌊x⌋ - ⌊x'⌋ := by ring
    simp [h1, h2, Set.indicator, not_lt.mpr h1, not_lt.mpr h2, e]
  · simp [h1, h2, Set.indicator, not_le.mp h2]
    congr 1; ring
  · simp [h1, h2, Set.indicator, not_le.mp h1]
    congr 1; ring
  · simp [h1, h2, Set.indicator]

theorem integrable_indicator_Ico (a b : ℝ) :
    Integrable ((Set.Ico a b).indicator (1 : ℝ → ℝ)) shiftMeasure :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Ico

theorem integral_indicator_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∫ V, (Set.Ico a b).indicator (1 : ℝ → ℝ) V ∂shiftMeasure = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ico, measureReal_def, shiftMeasure,
    Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico ha hb), Real.volume_Ico, ENNReal.toReal_ofReal']

theorem shiftStep_integrable (f : ℤ → ℝ) (x x' : ℝ) : Integrable (shiftStep f x x') shiftMeasure := by
  unfold shiftStep
  exact ((integrable_const _).add ((integrable_indicator_Ico _ _).const_mul _)).add
    ((integrable_indicator_Ico _ _).const_mul _)

theorem integral_shiftStep (f : ℤ → ℝ) (x x' : ℝ) :
    ∫ V, shiftStep f x x' V ∂shiftMeasure =
      f (⌊x⌋ - ⌊x'⌋) +
        (f (⌊x⌋ - ⌊x'⌋ + 1) - f (⌊x⌋ - ⌊x'⌋)) * max (Int.fract x - Int.fract x') 0 +
        (f (⌊x⌋ - ⌊x'⌋ - 1) - f (⌊x⌋ - ⌊x'⌋)) * max (Int.fract x' - Int.fract x) 0 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h0' := Int.fract_nonneg x'
  have h1' := Int.fract_lt_one x'
  unfold shiftStep
  have i1 : Integrable (fun _ : ℝ => f (⌊x⌋ - ⌊x'⌋)) shiftMeasure := integrable_const _
  have i2 : Integrable (fun V : ℝ => (f (⌊x⌋ - ⌊x'⌋ + 1) - f (⌊x⌋ - ⌊x'⌋)) *
      (Set.Ico (1 - Int.fract x) (1 - Int.fract x')).indicator 1 V) shiftMeasure :=
    (integrable_indicator_Ico _ _).const_mul _
  have i3 : Integrable (fun V : ℝ => (f (⌊x⌋ - ⌊x'⌋ - 1) - f (⌊x⌋ - ⌊x'⌋)) *
      (Set.Ico (1 - Int.fract x') (1 - Int.fract x)).indicator 1 V) shiftMeasure :=
    (integrable_indicator_Ico _ _).const_mul _
  have i12 : Integrable (fun V : ℝ => f (⌊x⌋ - ⌊x'⌋) +
      (f (⌊x⌋ - ⌊x'⌋ + 1) - f (⌊x⌋ - ⌊x'⌋)) *
        (Set.Ico (1 - Int.fract x) (1 - Int.fract x')).indicator 1 V) shiftMeasure := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_indicator_Ico (by linarith) (by linarith),
    integral_indicator_Ico (by linarith) (by linarith)]
  simp only [integral_const, probReal_univ, one_smul]
  have e1 : 1 - Int.fract x' - (1 - Int.fract x) = Int.fract x - Int.fract x' := by ring
  have e2 : 1 - Int.fract x - (1 - Int.fract x') = Int.fract x' - Int.fract x := by ring
  rw [e1, e2]

/-- If `h` is affine on every cell `[n, n + 1]`, the mean of the rounded values is the true
value. -/
theorem integral_shiftStep_eq {h : ℝ → ℝ}
    (hc : ∀ (n : ℤ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → h (n + δ) = (1 - δ) * h n + δ * h (n + 1))
    (x x' : ℝ) : ∫ V, shiftStep (fun n => h n) x x' V ∂shiftMeasure = h (x - x') := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h0' := Int.fract_nonneg x'
  have h1' := Int.fract_lt_one x'
  have hx : x - x' = ((⌊x⌋ - ⌊x'⌋ : ℤ) : ℝ) + (Int.fract x - Int.fract x') := by
    push_cast
    linarith [Int.floor_add_fract x, Int.floor_add_fract x']
  rw [integral_shiftStep, hx]
  rcases le_total (Int.fract x') (Int.fract x) with hle | hle
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle),
      hc _ _ (sub_nonneg.mpr hle) (by linarith)]
    push_cast
    ring
  · have e : ((⌊x⌋ - ⌊x'⌋ : ℤ) : ℝ) + (Int.fract x - Int.fract x') =
        ((⌊x⌋ - ⌊x'⌋ - 1 : ℤ) : ℝ) + (1 + (Int.fract x - Int.fract x')) := by
      push_cast; ring
    rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle), e,
      hc _ _ (by linarith) (by linarith)]
    push_cast
    ring_nf

/-- If `h` lies above its chords on every cell `[n, n + 1]`, the mean of the rounded values is
at most the true value. -/
theorem integral_shiftStep_le {h : ℝ → ℝ}
    (hc : ∀ (n : ℤ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (1 - δ) * h n + δ * h (n + 1) ≤ h (n + δ))
    (x x' : ℝ) : ∫ V, shiftStep (fun n => h n) x x' V ∂shiftMeasure ≤ h (x - x') := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h0' := Int.fract_nonneg x'
  have h1' := Int.fract_lt_one x'
  have hx : x - x' = ((⌊x⌋ - ⌊x'⌋ : ℤ) : ℝ) + (Int.fract x - Int.fract x') := by
    push_cast
    linarith [Int.floor_add_fract x, Int.floor_add_fract x']
  rw [integral_shiftStep, hx]
  rcases le_total (Int.fract x') (Int.fract x) with hle | hle
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
    refine le_trans (le_of_eq ?_) (hc _ _ (sub_nonneg.mpr hle) (by linarith))
    push_cast
    ring
  · have e : ((⌊x⌋ - ⌊x'⌋ : ℤ) : ℝ) + (Int.fract x - Int.fract x') =
        ((⌊x⌋ - ⌊x'⌋ - 1 : ℤ) : ℝ) + (1 + (Int.fract x - Int.fract x')) := by
      push_cast; ring
    rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle), e]
    refine le_trans (le_of_eq ?_) (hc _ _ (by linarith) (by linarith))
    push_cast
    ring_nf

/-! ## Grid restrictions: cells, and the envelope -/

/-- `W` in grid units. -/
def gridK (s : ℝ) : ℝ := kernel (s / 24)
/-- `z` in grid units. -/
def gridZ (s : ℝ) : ℝ := zScore (s / 24)
/-- `ψ` in grid units. -/
def gridP (s : ℝ) : ℝ := psi (s / 24)

/-- A tent with integer half-width is affine between consecutive integers. -/
theorem tent_cell {c : ℤ} (hc : 0 < c) (n : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    max 0 (1 - |(n : ℝ) + δ| / c) =
      (1 - δ) * max 0 (1 - |(n : ℝ)| / c) + δ * max 0 (1 - |(n : ℝ) + 1| / c) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rcases le_or_gt 0 n with hn | hn
  · have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ n + δ), abs_of_nonneg hnR,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ n + 1)]
    rcases le_or_gt c n with hcn | hcn
    · have hcnR : (c : ℝ) ≤ n := by exact_mod_cast hcn
      rw [max_eq_left (by rw [sub_nonpos, one_le_div hcR]; linarith),
        max_eq_left (by rw [sub_nonpos, one_le_div hcR]; linarith),
        max_eq_left (by rw [sub_nonpos, one_le_div hcR]; linarith)]
      ring
    · have hcn' : n + 1 ≤ c := hcn
      have hcnR : (n : ℝ) + 1 ≤ c := by exact_mod_cast hcn'
      rw [max_eq_right (by rw [sub_nonneg, div_le_one hcR]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_one hcR]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_one hcR]; linarith)]
      field_simp
      ring
  · have hn' : n + 1 ≤ 0 := hn
    have hnR : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast hn'
    rw [abs_of_nonpos (by linarith : (n : ℝ) + δ ≤ 0), abs_of_nonpos (by linarith : (n : ℝ) ≤ 0),
      abs_of_nonpos hnR]
    rcases le_or_gt (-c) n with hcn | hcn
    · have hcnR : -(c : ℝ) ≤ n := by exact_mod_cast hcn
      rw [max_eq_right (by rw [sub_nonneg, div_le_one hcR]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_one hcR]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_one hcR]; linarith)]
      field_simp
      ring
    · have hcn' : n + 1 ≤ -c := hcn
      have hcnR : (n : ℝ) + 1 ≤ -c := by exact_mod_cast hcn'
      rw [max_eq_left (by rw [sub_nonpos, one_le_div hcR]; linarith),
        max_eq_left (by rw [sub_nonpos, one_le_div hcR]; linarith),
        max_eq_left (by rw [sub_nonpos, one_le_div hcR]; linarith)]
      ring

/-- The kernel in grid units: two tents of half-widths `168` and `1`. -/
theorem kernel_grid (s : ℝ) : kernel (s / 24) =
    17 / 25 / 7 * max 0 (1 - |s| / ((168 : ℤ) : ℝ)) +
      8 / 25 * 24 * max 0 (1 - |s| / ((1 : ℤ) : ℝ)) := by
  have e1 : |s / 24| / 7 = |s| / ((168 : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; push_cast; ring
  have e2 : 24 * |s / 24| = |s| / ((1 : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; push_cast; ring
  unfold kernel
  rw [e1, e2]

/-- `W` is affine between consecutive nodes. -/
theorem kernel_cell (n : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    gridK (n + δ) = (1 - δ) * gridK n + δ * gridK (n + 1) := by
  unfold gridK
  rw [kernel_grid, kernel_grid, kernel_grid, tent_cell (by norm_num : (0 : ℤ) < 168) n δ h0 h1,
    tent_cell (by norm_num : (0 : ℤ) < 1) n δ h0 h1]
  ring

/-- `z` lies above its chords between consecutive nodes. -/
theorem zScore_cell (n : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1 - δ) * gridZ n + δ * gridZ (n + 1) ≤ gridZ (n + δ) := by
  have hk := kernel_cell n δ h0 h1
  unfold gridK at hk
  unfold gridZ zScore vCharge
  rw [hk]
  generalize kernel ((n : ℝ) / 24) = A
  generalize kernel (((n : ℝ) + 1) / 24) = B
  have a1 := mul_le_mul_of_nonneg_left (min_le_left (A / 2) cCharge) (sub_nonneg.mpr h1)
  have a2 := mul_le_mul_of_nonneg_left (min_le_left (B / 2) cCharge) h0
  have b1 := mul_le_mul_of_nonneg_left (min_le_right (A / 2) cCharge) (sub_nonneg.mpr h1)
  have b2 := mul_le_mul_of_nonneg_left (min_le_right (B / 2) cCharge) h0
  have m : (1 - δ) * min (A / 2) cCharge + δ * min (B / 2) cCharge ≤
      min (((1 - δ) * A + δ * B) / 2) cCharge :=
    le_min (by linarith only [a1, a2]) (by linarith only [b1, b2])
  linarith only [m]

theorem profile_far {y : ℝ} (h : 9 / 2 ≤ y) : profile y = 0 := by
  unfold profile; rw [if_pos (Or.inr h)]

theorem profile_neg {y : ℝ} (h : y < 0) : profile y = 0 := by
  unfold profile; rw [if_pos (Or.inl h)]

/-- The profile on the closed piece `[j/2, (j+1)/2]`. -/
theorem profile_piece {j : ℕ} (hj : j ≤ 8) {y : ℝ} (h1 : (j : ℝ) / 2 ≤ y)
    (h2 : y ≤ ((j : ℝ) + 1) / 2) :
    profile y = (profileHeights.getD j 0 * (1 - (2 * y - j)) +
      profileHeights.getD (j + 1) 0 * (2 * y - j)) / 1000 := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjR : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  rcases lt_or_eq_of_le h2 with h2 | h2
  · have hfl : ⌊2 * y⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith)]; constructor <;> linarith
    unfold profile
    rw [if_neg (by rw [not_or, not_lt, not_le]; constructor <;> linarith), hfl]
  · have e : 2 * y - j = 1 := by rw [h2]; ring
    rw [e]
    rcases Nat.lt_or_ge j 8 with hj8 | hj8
    · have hfl : ⌊2 * y⌋₊ = j + 1 := by
        rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
      have hjR' : (j : ℝ) + 1 ≤ 8 := by exact_mod_cast hj8
      unfold profile
      rw [if_neg (by rw [not_or, not_lt, not_le]; constructor <;> linarith), hfl]
      have e' : 2 * y - ((j + 1 : ℕ) : ℝ) = 0 := by push_cast; rw [h2]; ring
      rw [e']; ring
    · have hj8' : j = 8 := le_antisymm hj hj8
      subst hj8'
      rw [profile_far (by rw [h2]; norm_num)]
      simp [profileHeights]

/-- The profile is affine between consecutive nodes. -/
theorem profile_cell (n : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    profile (((n : ℝ) + δ) / 24) =
      (1 - δ) * profile ((n : ℝ) / 24) + δ * profile (((n : ℝ) + 1) / 24) := by
  rcases le_or_gt 108 n with hn | hn
  · have hnR : (108 : ℝ) ≤ n := by exact_mod_cast hn
    rw [profile_far (by linarith), profile_far (by linarith), profile_far (by linarith)]
    ring
  · have hj : n / 12 ≤ 8 := by omega
    have ha : 12 * (n / 12) ≤ n := by omega
    have hb : n + 1 ≤ 12 * (n / 12 + 1) := by omega
    have haR : (12 : ℝ) * ((n / 12 : ℕ) : ℝ) ≤ n := by exact_mod_cast ha
    have hbR : (n : ℝ) + 1 ≤ 12 * (((n / 12 : ℕ) : ℝ) + 1) := by exact_mod_cast hb
    rw [profile_piece hj (y := ((n : ℝ) + δ) / 24) (by linarith) (by linarith),
      profile_piece hj (y := (n : ℝ) / 24) (by linarith) (by linarith),
      profile_piece hj (y := ((n : ℝ) + 1) / 24) (by linarith) (by linarith)]
    ring

theorem psi_in {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 32) : psi y = profile y + profile (32 - y) := by
  unfold psi; rw [if_pos ⟨h0, h1⟩]

theorem psi_cell_nat {m : ℕ} (hm : m ≤ 767) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    gridP ((m : ℝ) + δ) = (1 - δ) * gridP m + δ * gridP ((m : ℝ) + 1) := by
  have hmR : (m : ℝ) ≤ 767 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : ((767 - m : ℕ) : ℝ) = 767 - m := by rw [Nat.cast_sub hm]; norm_num
  have c1 := profile_cell m δ h0 h1
  have c2 := profile_cell (767 - m) (1 - δ) (by linarith) (by linarith)
  have e1 : 32 - ((m : ℝ) + δ) / 24 = (((767 - m : ℕ) : ℝ) + (1 - δ)) / 24 := by rw [hc]; ring
  have e2 : 32 - (m : ℝ) / 24 = (((767 - m : ℕ) : ℝ) + 1) / 24 := by rw [hc]; ring
  have e3 : 32 - ((m : ℝ) + 1) / 24 = ((767 - m : ℕ) : ℝ) / 24 := by rw [hc]; ring
  unfold gridP
  rw [psi_in (by positivity) (by linarith), psi_in (by positivity) (by linarith),
    psi_in (by positivity) (by linarith), e1, e2, e3, c1, c2]
  ring

/-- `ψ` is affine between consecutive nodes of `[0, 32]`. -/
theorem psi_cell {n : ℤ} (hn0 : 0 ≤ n) (hn1 : n ≤ 767) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    gridP (n + δ) = (1 - δ) * gridP n + δ * gridP (n + 1) := by
  lift n to ℕ using hn0
  have h := psi_cell_nat (m := n) (by omega) δ h0 h1
  exact_mod_cast h

/-- The kernel decreases with the distance. -/
theorem kernel_anti {a b : ℝ} (h : |a| ≤ |b|) : kernel b ≤ kernel a := by
  have h1 : max 0 (1 - |b| / 7) ≤ max 0 (1 - |a| / 7) := max_le_max le_rfl (by linarith)
  have h2 : max 0 (1 - 24 * |b|) ≤ max 0 (1 - 24 * |a|) := max_le_max le_rfl (by linarith)
  have k1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 17 / 25 / 7)
  have k2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 8 / 25 * 24)
  unfold kernel
  linarith only [k1, k2]

theorem vCharge_far {y : ℝ} (h : 7 ≤ |y|) : vCharge y = 0 := by
  have hk : kernel y = 0 := by
    unfold kernel
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  unfold vCharge
  rw [hk, zero_div]
  exact min_eq_left (by norm_num [cCharge])

theorem vCharge_nonneg (y : ℝ) : 0 ≤ vCharge y :=
  le_min (div_nonneg (kernel_nonneg _) (by norm_num)) (by norm_num [cCharge])

theorem vGrid_nonneg (n : ℤ) : 0 ≤ vGrid n :=
  le_min (by norm_num [cCharge]) (div_nonneg (kernel_nonneg _) (by norm_num))

theorem envelope_nonneg (n : ℤ) : 0 ≤ envelope n := by
  unfold envelope
  split_ifs
  · exact le_rfl
  · exact profile_nonneg _

/-- The grid ordinate dominates `v` at every shift. -/
theorem vCharge_le_vGrid (y t V : ℝ) :
    vCharge (y - t) ≤ vGrid (⌊24 * y + V⌋ - ⌊24 * t + V⌋) := by
  have a1 := Int.floor_le (24 * y + V)
  have a2 := Int.lt_floor_add_one (24 * y + V)
  have b1 := Int.floor_le (24 * t + V)
  have b2 := Int.lt_floor_add_one (24 * t + V)
  generalize ⌊24 * y + V⌋ = J at *
  generalize ⌊24 * t + V⌋ = I at *
  have hD : |((J - I : ℤ) : ℝ)| ≤ 24 * |y - t| + 1 := by
    push_cast
    exact abs_le.mpr ⟨by linarith only [neg_abs_le (y - t), a2, b1],
      by linarith only [le_abs_self (y - t), a1, b2]⟩
  have hM0 : (0 : ℝ) ≤ ((max 0 (|J - I| - 1) : ℤ) : ℝ) := by
    exact_mod_cast le_max_left 0 (|J - I| - 1)
  have hM1 : ((max 0 (|J - I| - 1) : ℤ) : ℝ) ≤ 24 * |y - t| := by
    push_cast at hD ⊢
    exact max_le (by positivity) (by linarith only [hD])
  have hk : kernel (y - t) ≤ kernel (((max 0 (|J - I| - 1) : ℤ) : ℝ) / 24) :=
    kernel_anti (by rw [abs_of_nonneg (by positivity)]; linarith only [hM1])
  unfold vCharge vGrid
  exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by linarith only [hk]))

theorem profileHeights_succ_le (j : ℕ) :
    profileHeights.getD (j + 1) 0 ≤ profileHeights.getD j 0 := by
  unfold profileHeights
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp <;> norm_num

theorem profileHeights_anti {i j : ℕ} (h : i ≤ j) :
    profileHeights.getD j 0 ≤ profileHeights.getD i 0 :=
  antitone_nat_of_succ_le (f := fun j => profileHeights.getD j 0) profileHeights_succ_le h

/-- The profile is nonincreasing on the nonnegative axis. -/
theorem profile_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : profile b ≤ profile a := by
  rcases le_or_gt (9 / 2) b with hb | hb
  · rw [profile_far hb]; exact profile_nonneg a
  · have hja1 : (⌊2 * a⌋₊ : ℝ) ≤ 2 * a := Nat.floor_le (by linarith)
    have hja2 : 2 * a < ⌊2 * a⌋₊ + 1 := Nat.lt_floor_add_one _
    have hjb1 : (⌊2 * b⌋₊ : ℝ) ≤ 2 * b := Nat.floor_le (by linarith)
    have hjb2 : 2 * b < ⌊2 * b⌋₊ + 1 := Nat.lt_floor_add_one _
    have hjab : ⌊2 * a⌋₊ ≤ ⌊2 * b⌋₊ := Nat.floor_le_floor (by linarith)
    have hjb8 : ⌊2 * b⌋₊ ≤ 8 := by
      have h : (⌊2 * b⌋₊ : ℝ) < 9 := by linarith
      have h' : ⌊2 * b⌋₊ < 9 := by exact_mod_cast h
      omega
    generalize ⌊2 * a⌋₊ = ja at *
    generalize ⌊2 * b⌋₊ = jb at *
    rw [profile_piece hjb8 (by linarith) (by linarith),
      profile_piece (hjab.trans hjb8) (by linarith) (by linarith)]
    have sa := profileHeights_succ_le ja
    have sb := profileHeights_succ_le jb
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    rcases hjab.eq_or_lt with h | h
    · subst h
      nlinarith [mul_nonneg (sub_nonneg.mpr sa) (by linarith : (0 : ℝ) ≤ 2 * b - 2 * a)]
    · have hmid : profileHeights.getD jb 0 ≤ profileHeights.getD (ja + 1) 0 :=
        profileHeights_anti h
      nlinarith [mul_nonneg (sub_nonneg.mpr sa) (by linarith : (0 : ℝ) ≤ 1 - (2 * a - ja)),
        mul_nonneg (sub_nonneg.mpr sb) (by linarith : (0 : ℝ) ≤ 2 * b - jb)]

theorem profile_le_envelope {u : ℝ} {n : ℤ} (h1 : 0 ≤ u → 0 ≤ n) (h2 : (n : ℝ) - 2 ≤ 24 * u) :
    profile u ≤ envelope n := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [profile_neg hu]; exact envelope_nonneg n
  · have hM0 : (0 : ℝ) ≤ ((max 0 (n - 2) : ℤ) : ℝ) := by exact_mod_cast le_max_left 0 (n - 2)
    have hM1 : ((max 0 (n - 2) : ℤ) : ℝ) ≤ 24 * u := by
      push_cast
      exact max_le (by positivity) h2
    unfold envelope
    rw [if_neg (not_lt.mpr (h1 hu))]
    exact profile_anti (by positivity) (by linarith only [hM1])

/-- A rightward piece with peak `p`. -/
theorem env_right (p y : ℝ) {V : ℝ} (hV : V ∈ Set.Ico (0 : ℝ) 1) :
    profile (y - p) ≤ envelope (⌊24 * y + V⌋ - ⌊24 * p⌋) := by
  refine profile_le_envelope (fun h => sub_nonneg.mpr (Int.floor_le_floor ?_)) ?_
  · linarith only [h, hV.1]
  · push_cast
    linarith only [Int.floor_le (24 * y + V), Int.lt_floor_add_one (24 * p), hV.2]

/-- A leftward piece with peak `p`. -/
theorem env_left (p y : ℝ) {V : ℝ} (hV : V ∈ Set.Ico (0 : ℝ) 1) :
    profile (p - y) ≤ envelope (⌈24 * p⌉ - ⌊24 * y + V⌋) := by
  refine profile_le_envelope (fun h => ?_) ?_
  · have h1 : ((⌊24 * y + V⌋ : ℤ) : ℝ) < ((⌈24 * p⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith only [Int.floor_le (24 * y + V), Int.le_ceil (24 * p), h, hV.2]
    have h2 : ⌊24 * y + V⌋ < ⌈24 * p⌉ + 1 := by exact_mod_cast h1
    omega
  · push_cast
    linarith only [Int.lt_floor_add_one (24 * y + V), Int.ceil_lt_add_one (24 * p), hV.1]

theorem psi_le_sum (x : ℝ) : psi x ≤ profile x + profile (32 - x) := by
  unfold psi
  split_ifs
  · exact le_rfl
  · exact add_nonneg (profile_nonneg _) (profile_nonneg _)

/-- The subtracted term is dominated by the grid ordinate times one oriented, translated
envelope, at every shift. -/
theorem envelope_bound (t : ℝ) (neg : Bool) (r : ℝ) :
    ∃ (right : Bool) (k : ℤ), ∀ (y V : ℝ), V ∈ Set.Ico (0 : ℝ) 1 →
      vCharge (y - t) * psi (isoR neg r y) ≤
        vGrid (⌊24 * y + V⌋ - ⌊24 * t + V⌋) *
          envelope (if right then ⌊24 * y + V⌋ - k else k - ⌊24 * y + V⌋) := by
  have key : ∀ (right : Bool) (k : ℤ),
      (∀ y V : ℝ, V ∈ Set.Ico (0 : ℝ) 1 → |y - t| < 7 →
        psi (isoR neg r y) ≤
          envelope (if right then ⌊24 * y + V⌋ - k else k - ⌊24 * y + V⌋)) →
      ∀ (y V : ℝ), V ∈ Set.Ico (0 : ℝ) 1 →
        vCharge (y - t) * psi (isoR neg r y) ≤
          vGrid (⌊24 * y + V⌋ - ⌊24 * t + V⌋) *
            envelope (if right then ⌊24 * y + V⌋ - k else k - ⌊24 * y + V⌋) := by
    intro right k h y V hV
    rcases le_or_gt 7 |y - t| with hfar | hnear
    · rw [vCharge_far hfar, zero_mul]
      exact mul_nonneg (vGrid_nonneg _) (envelope_nonneg _)
    · exact mul_le_mul (vCharge_le_vGrid y t V) (h y V hV hnear) (psi_nonneg _) (vGrid_nonneg _)
  by_cases hg : isoR neg r t < 16
  · cases neg
    · refine ⟨true, ⌊24 * (-r)⌋, key _ _ fun y V hV hnear => ?_⟩
      have hn := abs_lt.mp hnear
      simp only [isoR, Bool.false_eq_true, if_false, if_true] at hg ⊢
      refine (psi_le_sum _).trans ?_
      rw [profile_far (y := 32 - (y + r)) (by linarith only [hg, hn.2]), add_zero]
      have h := env_right (-r) y hV
      rwa [sub_neg_eq_add] at h
    · refine ⟨false, ⌈24 * r⌉, key _ _ fun y V hV hnear => ?_⟩
      have hn := abs_lt.mp hnear
      simp only [isoR, Bool.false_eq_true, if_false, if_true] at hg ⊢
      refine (psi_le_sum _).trans ?_
      rw [profile_far (y := 32 - (-y + r)) (by linarith only [hg, hn.1]), add_zero]
      have h := env_left r y hV
      rwa [sub_eq_neg_add] at h
  · rw [not_lt] at hg
    cases neg
    · refine ⟨false, ⌈24 * (32 - r)⌉, key _ _ fun y V hV hnear => ?_⟩
      have hn := abs_lt.mp hnear
      simp only [isoR, Bool.false_eq_true, if_false] at hg ⊢
      refine (psi_le_sum _).trans ?_
      rw [profile_far (y := y + r) (by linarith only [hg, hn.1]), zero_add]
      have h := env_left (32 - r) y hV
      have e : 32 - r - y = 32 - (y + r) := by ring
      rwa [e] at h
    · refine ⟨true, ⌊24 * (r - 32)⌋, key _ _ fun y V hV hnear => ?_⟩
      have hn := abs_lt.mp hnear
      simp only [isoR, if_true] at hg ⊢
      refine (psi_le_sum _).trans ?_
      rw [profile_far (y := -y + r) (by linarith only [hg, hn.2]), zero_add]
      have h := env_right (r - 32) y hV
      have e : y - (r - 32) = 32 - (-y + r) := by ring
      rwa [e] at h

/-- **The common rounding.** For a seed `y` in `(0, 32)` with common mass `w ≥ 0`, a centre
`t` and a real isometry, there are node indices `J a`, `i` in `[0, 768]` and one oriented,
translated grid envelope such that the grid value of the functional of §4 is at most its
true value. Here `J a = ⌊24 y a + V⌋` and `i = ⌊24 t + V⌋` for one shift `V ∈ [0, 1)`. -/
theorem rounding {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32)
    (neg : Bool) (r : ℝ) :
    ∃ (J : ι → ℤ) (i : ℤ) (right : Bool) (k : ℤ),
      (∀ a ∈ S, J a ∈ Icc (0 : ℤ) 768) ∧ i ∈ Icc (0 : ℤ) 768 ∧
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (((J a - J a' : ℤ) : ℝ) / 24) +
        2 * sCoef * w * ∑ a ∈ S, (zScore (((J a - i : ℤ) : ℝ) / 24) -
            vGrid (J a - i) * envelope (if right then J a - k else k - J a)) +
        2 * cCharge * sCoef ^ 2 * psi ((i : ℝ) / 24) ≤
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S,
          (zScore (y a - t) - vCharge (y a - t) * psi (isoR neg r (y a))) +
        2 * cCharge * sCoef ^ 2 * psi t := by
  obtain ⟨right, k, hE⟩ := envelope_bound t neg r
  have hs0 : (0 : ℝ) ≤ sCoef := by norm_num [sCoef]
  have hc0 : (0 : ℝ) ≤ cCharge := by norm_num [cCharge]
  let G1 : ℝ → ℝ := fun V =>
    ∑ a ∈ S, ∑ a' ∈ S, shiftStep (fun n => gridK n) (24 * y a) (24 * y a') V
  let G2 : ℝ → ℝ := fun V =>
    ∑ a ∈ S, (shiftStep (fun n => gridZ n) (24 * y a) (24 * t) V -
      vCharge (y a - t) * psi (isoR neg r (y a)))
  let G3 : ℝ → ℝ := fun V => shiftStep (fun n => gridP n) (24 * t) 0 V
  have i1 : Integrable G1 shiftMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => shiftStep_integrable _ _ _
  have i2 : Integrable G2 shiftMeasure :=
    integrable_finsetSum _ fun a _ => (shiftStep_integrable _ _ _).sub (integrable_const _)
  have i3 : Integrable G3 shiftMeasure := shiftStep_integrable _ _ _
  have I1 : ∫ V, G1 V ∂shiftMeasure = ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') := by
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun a' _ => shiftStep_integrable _ _ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun a' _ => shiftStep_integrable _ _ _]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [integral_shiftStep_eq kernel_cell, gridK]
    congr 1; ring
  have I2 : ∫ V, G2 V ∂shiftMeasure ≤
      ∑ a ∈ S, (zScore (y a - t) - vCharge (y a - t) * psi (isoR neg r (y a))) := by
    have k2 : ∀ a ∈ S, Integrable (fun V => shiftStep (fun n => gridZ n) (24 * y a) (24 * t) V -
        vCharge (y a - t) * psi (isoR neg r (y a))) shiftMeasure :=
      fun a _ => (shiftStep_integrable _ _ _).sub (integrable_const _)
    rw [integral_finsetSum _ k2]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_sub (shiftStep_integrable _ _ _) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have h := integral_shiftStep_le zScore_cell (24 * y a) (24 * t)
    have e : (24 * y a - 24 * t) / 24 = y a - t := by ring
    rw [gridZ, e] at h
    linarith only [h]
  have I3 : ∫ V, G3 V ∂shiftMeasure = psi t := by
    have hf0 := Int.fract_nonneg (24 * t)
    have hf1 := Int.fract_lt_one (24 * t)
    have hn0 : 0 ≤ ⌊24 * t⌋ := Int.floor_nonneg.mpr (by linarith only [ht.1])
    have hn1 : ⌊24 * t⌋ ≤ 767 := by
      have : ⌊24 * t⌋ < 768 := Int.floor_lt.mpr (by push_cast; linarith only [ht.2])
      omega
    rw [integral_shiftStep]
    simp only [Int.floor_zero, sub_zero, Int.fract_zero, zero_sub]
    rw [max_eq_left hf0, max_eq_right (neg_nonpos.mpr hf0), mul_zero, add_zero]
    have h := psi_cell hn0 hn1 _ hf0 hf1.le
    rw [Int.floor_add_fract] at h
    have e : gridP (24 * t) = psi t := by rw [gridP]; congr 1; ring
    rw [e] at h
    rw [h]; push_cast; ring
  let G : ℝ → ℝ := fun V =>
    w ^ 2 * G1 V + 2 * sCoef * w * G2 V + 2 * cCharge * sCoef ^ 2 * G3 V
  have j1 : Integrable (fun V => w ^ 2 * G1 V) shiftMeasure := i1.const_mul _
  have j2 : Integrable (fun V => 2 * sCoef * w * G2 V) shiftMeasure := i2.const_mul _
  have j3 : Integrable (fun V => 2 * cCharge * sCoef ^ 2 * G3 V) shiftMeasure := i3.const_mul _
  have j12 : Integrable (fun V => w ^ 2 * G1 V + 2 * sCoef * w * G2 V) shiftMeasure := j1.add j2
  have iG : Integrable G shiftMeasure := j12.add j3
  have IG : ∫ V, G V ∂shiftMeasure =
      w ^ 2 * ∫ V, G1 V ∂shiftMeasure + 2 * sCoef * w * ∫ V, G2 V ∂shiftMeasure +
        2 * cCharge * sCoef ^ 2 * ∫ V, G3 V ∂shiftMeasure := by
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  obtain ⟨V, hV, hle⟩ := exists_shift_le_integral iG
  have hfl : ∀ x : ℝ, 0 < x → x < 768 → ⌊x + V⌋ ∈ Icc (0 : ℤ) 768 := by
    intro x hx0 hx1
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_nonneg.mpr (by linarith only [hx0, hV.1]), ?_⟩
    have : ⌊x + V⌋ < 769 := Int.floor_lt.mpr (by push_cast; linarith only [hx1, hV.2])
    omega
  refine ⟨fun a => ⌊24 * y a + V⌋, ⌊24 * t + V⌋, right, k,
    fun a ha => hfl _ (by linarith only [(hy a ha).1]) (by linarith only [(hy a ha).2]),
    hfl _ (by linarith only [ht.1]) (by linarith only [ht.2]), ?_⟩
  have T1 : ∑ a ∈ S, ∑ a' ∈ S,
      kernel (((⌊24 * y a + V⌋ - ⌊24 * y a' + V⌋ : ℤ) : ℝ) / 24) = G1 V :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
      shiftStep_eq (fun n => gridK n) (24 * y a) (24 * y a') hV
  have T2 : ∑ a ∈ S, (zScore (((⌊24 * y a + V⌋ - ⌊24 * t + V⌋ : ℤ) : ℝ) / 24) -
      vGrid (⌊24 * y a + V⌋ - ⌊24 * t + V⌋) *
        envelope (if right then ⌊24 * y a + V⌋ - k else k - ⌊24 * y a + V⌋)) ≤ G2 V := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : zScore (((⌊24 * y a + V⌋ - ⌊24 * t + V⌋ : ℤ) : ℝ) / 24) =
        shiftStep (fun n => gridZ n) (24 * y a) (24 * t) V :=
      shiftStep_eq (fun n => gridZ n) (24 * y a) (24 * t) hV
    have h2 := hE (y a) V hV
    linarith only [h1, h2]
  have T3 : psi (((⌊24 * t + V⌋ : ℤ) : ℝ) / 24) = G3 V := by
    have h := shiftStep_eq (fun n => gridP n) (24 * t) 0 hV
    rw [zero_add, Int.floor_eq_zero_iff.mpr hV, sub_zero] at h
    exact h
  rw [I1, I3] at IG
  have hA : 2 * sCoef * w * ∑ a ∈ S,
      (zScore (((⌊24 * y a + V⌋ - ⌊24 * t + V⌋ : ℤ) : ℝ) / 24) -
        vGrid (⌊24 * y a + V⌋ - ⌊24 * t + V⌋) *
          envelope (if right then ⌊24 * y a + V⌋ - k else k - ⌊24 * y a + V⌋)) ≤
      2 * sCoef * w * G2 V := mul_le_mul_of_nonneg_left T2 (by positivity)
  have hB : 2 * sCoef * w * ∫ V, G2 V ∂shiftMeasure ≤ 2 * sCoef * w *
      ∑ a ∈ S, (zScore (y a - t) - vCharge (y a - t) * psi (isoR neg r (y a))) :=
    mul_le_mul_of_nonneg_left I2 (by positivity)
  have hG : G V = w ^ 2 * G1 V + 2 * sCoef * w * G2 V + 2 * cCharge * sCoef ^ 2 * G3 V := rfl
  rw [T1, T3]
  linarith only [hA, hB, hle, IG, hG]

end

end ErdosSwarm.Erdos530Gap103
