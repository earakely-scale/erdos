import ErdosSwarm.Erdos530Gap75.Data
import ErdosSwarm.Erdos530Gap103.SeedLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor

/-!
# From the grid inequality to the seed lower bound (74/75 plan, brief A3ac)

`seed_lower_of_grid : GridLower P → SeedLower P`, the statement of `Plan.lean`, for every
allocation table `P` (§2 (4) and the last paragraph of §3 of
`experiments/erdos530/upper-smaller-k3/NOTES.md`).

For a shift `v ∈ (0, 1)` round the seed and the outsider to the nodes `⌊16y + v⌋` of the
mesh `1/16`. The rounded masses satisfy the grid inequality with the integer isometry
`gridIso neg r v`. Averaging over `v`:

* the rounded score has mean `score` by definition;
* the grid energy has mean `kernel (y − y')`, because the kernel is affine between
  consecutive mesh points (`kernel_mesh`) and the difference of the two rounded indices
  takes only the values `⌊d⌋`, `⌊d⌋ + 1`, with mean `d` (`integral_floor_sub`).

The image of the rounded outsider stays in `[0, 512]` for every shift, also when `g(t)` is an
endpoint `0` or `32`, except for a reflection with `g(t) = 0` at the single shift where
`16t + v` is an integer; one point does not change the integral (`integral_pos_off_point`).

The lemmas on shift averages (`integral_floor_add`, `integral_floor_sub`,
`integral_gridWeight_floor`, `intervalIntegrable_roundedScore`) are stated for reuse by the
charging lemma (brief A1b).
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset MeasureTheory
open ErdosSwarm.Erdos530Gap103 (iso isoR sum_by_index)

noncomputable section

/- ## The kernel between mesh points -/

/-- A tent whose half-width is a multiple of the mesh is affine between consecutive mesh
points. -/
theorem tent_mesh {h : ℝ} (k : ℕ) (hk : 0 < k) (hh : h = k / 16) (n : ℤ) {f : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    tent h (((n : ℝ) + f) / 16) =
      (1 - f) * tent h ((n : ℝ) / 16) + f * tent h (((n : ℝ) + 1) / 16) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have e : ∀ z : ℝ, tent h (z / 16) = max 0 (1 - |z| / k) / h := fun z => by
    unfold tent
    rw [hh, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    congr 2
    field_simp
  rw [e, e, e]
  have hh0 : 0 < h := by rw [hh]; positivity
  suffices H : max 0 (1 - |(n : ℝ) + f| / k) =
      (1 - f) * max 0 (1 - |(n : ℝ)| / k) + f * max 0 (1 - |(n : ℝ) + 1| / k) by
    rw [H]; ring
  rcases le_or_gt 0 n with hn | hn
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hn', abs_of_nonneg (by linarith)]
    rcases le_or_gt (n + 1) (k : ℤ) with hnk | hnk
    · have hnk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
      have a1 : 0 ≤ 1 - ((n : ℝ) + f) / k := by
        rw [sub_nonneg, div_le_one hk']; linarith
      have a2 : 0 ≤ 1 - (n : ℝ) / k := by
        rw [sub_nonneg, div_le_one hk']; linarith
      have a3 : 0 ≤ 1 - ((n : ℝ) + 1) / k := by
        rw [sub_nonneg, div_le_one hk']; linarith
      rw [max_eq_right a1, max_eq_right a2, max_eq_right a3]
      field_simp
      ring
    · have hnk' : (k : ℝ) ≤ n := by exact_mod_cast (show (k : ℤ) ≤ n by omega)
      have a1 : 1 - ((n : ℝ) + f) / k ≤ 0 := by
        rw [sub_nonpos, one_le_div hk']; linarith
      have a2 : 1 - (n : ℝ) / k ≤ 0 := by
        rw [sub_nonpos, one_le_div hk']; linarith
      have a3 : 1 - ((n : ℝ) + 1) / k ≤ 0 := by
        rw [sub_nonpos, one_le_div hk']; linarith
      rw [max_eq_left a1, max_eq_left a2, max_eq_left a3]
      ring
  · have hn' : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast (show n + 1 ≤ 0 by omega)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos hn']
    rcases le_or_gt (-n) (k : ℤ) with hnk | hnk
    · have hnk' : -(n : ℝ) ≤ k := by exact_mod_cast hnk
      have a1 : 0 ≤ 1 - -((n : ℝ) + f) / k := by
        rw [sub_nonneg, div_le_one hk']; linarith
      have a2 : 0 ≤ 1 - -(n : ℝ) / k := by
        rw [sub_nonneg, div_le_one hk']; linarith
      have a3 : 0 ≤ 1 - -((n : ℝ) + 1) / k := by
        rw [sub_nonneg, div_le_one hk']; linarith
      rw [max_eq_right a1, max_eq_right a2, max_eq_right a3]
      field_simp
      ring
    · have hnk' : (k : ℝ) ≤ -((n : ℝ) + 1) := by
        exact_mod_cast (show (k : ℤ) ≤ -(n + 1) by omega)
      have a1 : 1 - -((n : ℝ) + f) / k ≤ 0 := by
        rw [sub_nonpos, one_le_div hk']; linarith
      have a2 : 1 - -(n : ℝ) / k ≤ 0 := by
        rw [sub_nonpos, one_le_div hk']; linarith
      have a3 : 1 - -((n : ℝ) + 1) / k ≤ 0 := by
        rw [sub_nonpos, one_le_div hk']; linarith
      rw [max_eq_left a1, max_eq_left a2, max_eq_left a3]
      ring

/-- The kernel (1) is affine between consecutive points of the mesh `1/16`: all its knots
`0, ±1/16, ±1, …, ±7` are mesh points. -/
theorem kernel_mesh (n : ℤ) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    kernel (((n : ℝ) + f) / 16) = (1 - f) * gridWeight n + f * gridWeight (n + 1) := by
  unfold gridWeight kernel
  push_cast
  rw [tent_mesh 1 one_pos (by norm_num) n hf0 hf1,
    tent_mesh 16 (by norm_num) (by norm_num) n hf0 hf1,
    tent_mesh 32 (by norm_num) (by norm_num) n hf0 hf1,
    tent_mesh 48 (by norm_num) (by norm_num) n hf0 hf1,
    tent_mesh 64 (by norm_num) (by norm_num) n hf0 hf1,
    tent_mesh 80 (by norm_num) (by norm_num) n hf0 hf1,
    tent_mesh 96 (by norm_num) (by norm_num) n hf0 hf1,
    tent_mesh 112 (by norm_num) (by norm_num) n hf0 hf1]
  ring

theorem tent_le {h : ℝ} (hh : 0 < h) (y : ℝ) : tent h y ≤ 1 / h := by
  unfold tent
  refine div_le_div_of_nonneg_right (max_le zero_le_one ?_) hh.le
  have : 0 ≤ |y| / h := by positivity
  linarith

/-- The kernel is largest at the origin. -/
theorem kernel_le (y : ℝ) : kernel y ≤ 2929 / 700 := by
  unfold kernel
  have h0 := tent_le (by norm_num : (0 : ℝ) < 1 / 16) y
  have h1 := tent_le (by norm_num : (0 : ℝ) < 1) y
  have h2 := tent_le (by norm_num : (0 : ℝ) < 2) y
  have h3 := tent_le (by norm_num : (0 : ℝ) < 3) y
  have h4 := tent_le (by norm_num : (0 : ℝ) < 4) y
  have h5 := tent_le (by norm_num : (0 : ℝ) < 5) y
  have h6 := tent_le (by norm_num : (0 : ℝ) < 6) y
  have h7 := tent_le (by norm_num : (0 : ℝ) < 7) y
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  linarith

theorem gridWeight_nonneg (n : ℤ) : 0 ≤ gridWeight n := kernel_nonneg _

theorem gridWeight_le (n : ℤ) : gridWeight n ≤ 2929 / 700 := kernel_le _

/- ## Shares and node scores are bounded -/

theorem shareNum_mem (P : Allocation) (l i j : ℤ) : shareNum P l i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold shareNum
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · have h1 := P.mem l.toNat i (j - i)
    have h2 := P.mem l.toNat (l - j) (j - i)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem share_mem (P : Allocation) (g : Bool × ℤ) (i j : ℤ) :
    share P g i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold share
  split_ifs
  · have h1 := shareNum_mem P 512 i j
    have h2 := shareNum_mem P 512 (512 - i) (512 - j)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · exact shareNum_mem P _ _ _

theorem nodeScore_nonneg (P : Allocation) (i : ℤ) (g : Bool × ℤ) (j : ℤ) :
    0 ≤ nodeScore P i g j :=
  mul_nonneg (gridWeight_nonneg _) (share_mem P g i j).1

theorem nodeScore_le (P : Allocation) (i : ℤ) (g : Bool × ℤ) (j : ℤ) :
    nodeScore P i g j ≤ 2929 / 700 := by
  unfold nodeScore
  calc gridWeight (j - i) * share P g i j ≤ gridWeight (j - i) * 1 :=
        mul_le_mul_of_nonneg_left (share_mem P g i j).2 (gridWeight_nonneg _)
    _ ≤ 2929 / 700 := by rw [mul_one]; exact gridWeight_le _

/- ## Averages over the rounding shift -/

/-- The rounded index is integrable in the shift. -/
theorem intervalIntegrable_floor_add (x a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => ((⌊x + v⌋ : ℤ) : ℝ)) volume a b :=
  Monotone.intervalIntegrable fun _ _ h =>
    Int.cast_le.mpr (Int.floor_le_floor (by linarith))

/-- The fractional part has mean `1/2` over a period. -/
theorem integral_fract_add (x : ℝ) : ∫ v in (0 : ℝ)..1, Int.fract (x + v) = 1 / 2 := by
  have h1 : ∫ v in (0 : ℝ)..1, Int.fract (x + v) = ∫ u in x + 0..x + 1, Int.fract u :=
    intervalIntegral.integral_comp_add_left (fun u => Int.fract u) x
  have hper : Function.Periodic (fun u : ℝ => Int.fract u) 1 := fun u => Int.fract_add_one u
  have h2 : ∫ u in x + 0..x + 1, Int.fract u = ∫ u in (0 : ℝ)..0 + 1, Int.fract u := by
    rw [add_zero]
    exact hper.intervalIntegral_add_eq x 0
  have h3 : ∫ u in (0 : ℝ)..0 + 1, Int.fract u = ∫ u in (0 : ℝ)..1, u := by
    rw [zero_add, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu =>
      Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩
  rw [h1, h2, h3, integral_id]
  norm_num

/-- The rounded index `⌊x + v⌋` has mean `x` over the shift `v ∈ (0, 1)`. -/
theorem integral_floor_add (x : ℝ) : ∫ v in (0 : ℝ)..1, ((⌊x + v⌋ : ℤ) : ℝ) = x := by
  have hid : IntervalIntegrable (fun v : ℝ => v) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hlin : IntervalIntegrable (fun v : ℝ => x + v) volume 0 1 :=
    intervalIntegrable_const.add hid
  have hfr : IntervalIntegrable (fun v : ℝ => Int.fract (x + v)) volume 0 1 := by
    have : (fun v : ℝ => Int.fract (x + v)) = fun v => (x + v) - ((⌊x + v⌋ : ℤ) : ℝ) :=
      funext fun v => rfl
    rw [this]
    exact hlin.sub (intervalIntegrable_floor_add x 0 1)
  have e : (fun v : ℝ => ((⌊x + v⌋ : ℤ) : ℝ)) = fun v => (x + v) - Int.fract (x + v) :=
    funext fun v => by rw [Int.fract]; ring
  rw [e, intervalIntegral.integral_sub hlin hfr, integral_fract_add,
    intervalIntegral.integral_add intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, one_smul]
  norm_num

/-- The difference of two rounded indices takes only the two values around the real
difference. -/
theorem floor_sub_floor_mem (x x' v : ℝ) :
    ⌊x + v⌋ - ⌊x' + v⌋ = ⌊x - x'⌋ ∨ ⌊x + v⌋ - ⌊x' + v⌋ = ⌊x - x'⌋ + 1 := by
  have h1 : ⌊x - x'⌋ ≤ ⌊x + v⌋ - ⌊x' + v⌋ := by
    rw [← Int.sub_one_lt_iff, ← @Int.cast_lt ℝ]
    push_cast
    linarith [Int.floor_le (x - x'), Int.lt_floor_add_one (x + v), Int.floor_le (x' + v)]
  have h2 : ⌊x + v⌋ - ⌊x' + v⌋ ≤ ⌊x - x'⌋ + 1 := by
    rw [← Int.lt_add_one_iff, ← @Int.cast_lt ℝ]
    push_cast
    linarith [Int.lt_floor_add_one (x - x'), Int.floor_le (x + v),
      Int.lt_floor_add_one (x' + v)]
  omega

/-- The mean over the shift of a function of the difference of two rounded indices: the
difference is `⌊d⌋ + 1` with probability `{d}`, `d = x − x'`. -/
theorem integral_floor_sub (Φ : ℤ → ℝ) (x x' : ℝ) :
    IntervalIntegrable (fun v : ℝ => Φ (⌊x + v⌋ - ⌊x' + v⌋)) volume 0 1 ∧
    ∫ v in (0 : ℝ)..1, Φ (⌊x + v⌋ - ⌊x' + v⌋) =
      (1 - Int.fract (x - x')) * Φ ⌊x - x'⌋ + Int.fract (x - x') * Φ (⌊x - x'⌋ + 1) := by
  set n : ℤ := ⌊x - x'⌋ with hn
  have e : (fun v : ℝ => Φ (⌊x + v⌋ - ⌊x' + v⌋)) = fun v =>
      Φ n + (Φ (n + 1) - Φ n) *
        ((((⌊x + v⌋ : ℤ) : ℝ) - ((⌊x' + v⌋ : ℤ) : ℝ)) - n) := by
    funext v
    rcases floor_sub_floor_mem x x' v with h | h
    · have : ((⌊x + v⌋ : ℤ) : ℝ) - ((⌊x' + v⌋ : ℤ) : ℝ) = n := by exact_mod_cast h
      rw [h, this]; ring
    · have : ((⌊x + v⌋ : ℤ) : ℝ) - ((⌊x' + v⌋ : ℤ) : ℝ) = n + 1 := by exact_mod_cast h
      rw [h, this]; ring
  have hD : IntervalIntegrable (fun v : ℝ =>
      (((⌊x + v⌋ : ℤ) : ℝ) - ((⌊x' + v⌋ : ℤ) : ℝ)) - n) volume 0 1 :=
    ((intervalIntegrable_floor_add x 0 1).sub (intervalIntegrable_floor_add x' 0 1)).sub
      intervalIntegrable_const
  have hI : IntervalIntegrable (fun v : ℝ => (Φ (n + 1) - Φ n) *
      ((((⌊x + v⌋ : ℤ) : ℝ) - ((⌊x' + v⌋ : ℤ) : ℝ)) - n)) volume 0 1 := hD.const_mul _
  rw [e]
  refine ⟨intervalIntegrable_const.add hI, ?_⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const hI,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((intervalIntegrable_floor_add x 0 1).sub (intervalIntegrable_floor_add x' 0 1))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (intervalIntegrable_floor_add x 0 1)
      (intervalIntegrable_floor_add x' 0 1),
    integral_floor_add, integral_floor_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  have hf : Int.fract (x - x') = x - x' - n := rfl
  rw [hf]
  simp only [sub_zero, one_smul]
  ring

/-- The grid weight of two rounded points has mean `kernel (y − y')`. -/
theorem integral_gridWeight_floor (y y' : ℝ) :
    IntervalIntegrable (fun v : ℝ => gridWeight (⌊16 * y + v⌋ - ⌊16 * y' + v⌋)) volume 0 1 ∧
    ∫ v in (0 : ℝ)..1, gridWeight (⌊16 * y + v⌋ - ⌊16 * y' + v⌋) = kernel (y - y') := by
  obtain ⟨h1, h2⟩ := integral_floor_sub gridWeight (16 * y) (16 * y')
  refine ⟨h1, ?_⟩
  rw [h2, ← kernel_mesh _ (Int.fract_nonneg _) (Int.fract_lt_one _).le,
    Int.floor_add_fract]
  congr 1
  ring

/-- A function of three measurable integer-valued functions is measurable. -/
theorem measurable_of_three (Ψ : ℤ → ℤ → ℤ → ℝ) {f1 f2 f3 : ℝ → ℤ} (h1 : Measurable f1)
    (h2 : Measurable f2) (h3 : Measurable f3) : Measurable fun v => Ψ (f1 v) (f2 v) (f3 v) := by
  have hΨ : Measurable fun p : ℤ × ℤ × ℤ => Ψ p.1 p.2.1 p.2.2 := measurable_of_countable _
  exact hΨ.comp (h1.prodMk (h2.prodMk h3))

/-- The rounded score is a measurable function of the shift. -/
theorem measurable_roundedScore (P : Allocation) (t y : ℝ) (neg : Bool) (r : ℝ) :
    Measurable fun v : ℝ => roundedScore P t y neg r v := by
  have m1 : ∀ z : ℝ, Measurable fun v : ℝ => 16 * z + v := fun z => by fun_prop
  have hin : Measurable fun v : ℝ => (if neg then -v else v) - 16 * r := by
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  exact measurable_of_three (fun a b c => nodeScore P a (neg, -b - if neg then 1 else 0) c)
    (Measurable.floor (m1 t)) (Measurable.floor hin) (Measurable.floor (m1 y))

/-- The rounded score is integrable in the shift. -/
theorem intervalIntegrable_roundedScore (P : Allocation) (t y : ℝ) (neg : Bool) (r : ℝ)
    (a b : ℝ) : IntervalIntegrable (fun v : ℝ => roundedScore P t y neg r v) volume a b := by
  have hmeas := measurable_roundedScore P t y neg r
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 2929 / 700) ?_ hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  · exact measure_Ioc_lt_top.ne
  · rw [Real.norm_eq_abs, roundedScore, abs_of_nonneg (nodeScore_nonneg _ _ _ _)]
    exact nodeScore_le _ _ _ _

/-- A finite sum of interval integrable functions, written pointwise. -/
theorem intervalIntegrable_sum' {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ S, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun v => ∑ i ∈ S, g i v) volume a b := by
  have := IntervalIntegrable.sum S h
  rwa [Finset.sum_fn] at this

/-- A function that is positive on `(0, 1)` off one point has a positive integral. -/
theorem integral_pos_off_point {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (v0 : ℝ)
    (h : ∀ v ∈ Set.Ioo (0 : ℝ) 1, v ≠ v0 → 0 < f v) : 0 < ∫ v in (0 : ℝ)..1, f v := by
  by_cases hv : v0 ∈ Set.Ioo (0 : ℝ) 1
  · have i1 : IntervalIntegrable f volume 0 v0 :=
      hf.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hv.1.le hv.2.le))
    have i2 : IntervalIntegrable f volume v0 1 :=
      hf.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hv.1.le hv.2.le))
    have h1 : 0 < ∫ v in (0 : ℝ)..v0, f v :=
      intervalIntegral.intervalIntegral_pos_of_pos_on i1
        (fun v hv' => h v ⟨hv'.1, hv'.2.trans hv.2⟩ hv'.2.ne) hv.1
    have h2 : 0 < ∫ v in v0..1, f v :=
      intervalIntegral.intervalIntegral_pos_of_pos_on i2
        (fun v hv' => h v ⟨hv.1.trans hv'.1, hv'.2⟩ hv'.1.ne') hv.2
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    exact add_pos h1 h2
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on hf
      (fun v hv' => h v hv' fun e => hv (e ▸ hv')) one_pos

/- ## The image of the rounded outsider -/

/-- The integer isometry `gridIso neg r v` sends the rounded outsider into the nodes
`[0, 512]` when `g(t) ∈ [0, 32]`; for a reflection the shift must not make `16t + v` an
integer. -/
theorem iso_gridIso_mem {t r v : ℝ} (neg : Bool) (hgt : isoR neg r t ∈ Set.Icc (0 : ℝ) 32)
    (hv : neg = true → ((⌊16 * t + v⌋ : ℤ) : ℝ) ≠ 16 * t + v) :
    iso (gridIso neg r v) ⌊16 * t + v⌋ ∈ Icc (0 : ℤ) 512 := by
  rw [mem_Icc]
  cases neg
  · simp only [isoR, gridIso, iso, Bool.false_eq_true, if_false, Set.mem_Icc, sub_zero]
      at hgt ⊢
    constructor
    · have : ⌊v - 16 * r⌋ ≤ ⌊16 * t + v⌋ := Int.floor_le_floor (by linarith [hgt.1])
      omega
    · rw [← Int.lt_add_one_iff, ← @Int.cast_lt ℝ]
      push_cast
      linarith [hgt.2, Int.floor_le (16 * t + v), Int.lt_floor_add_one (v - 16 * r)]
  · simp only [isoR, gridIso, iso, if_true, Set.mem_Icc] at hgt ⊢
    have hlt : ((⌊16 * t + v⌋ : ℤ) : ℝ) < 16 * t + v :=
      lt_of_le_of_ne (Int.floor_le _) (hv rfl)
    constructor
    · have : ⌊16 * t + v⌋ + ⌊-v - 16 * r⌋ < 0 := by
        rw [← @Int.cast_lt ℝ]
        push_cast
        linarith [hgt.1, Int.floor_le (-v - 16 * r)]
      omega
    · have : -514 < ⌊16 * t + v⌋ + ⌊-v - 16 * r⌋ := by
        rw [← @Int.cast_lt ℝ]
        push_cast
        linarith [hgt.2, Int.lt_floor_add_one (16 * t + v),
          Int.lt_floor_add_one (-v - 16 * r)]
      omega

/-- For the reflection `y ↦ -y + 1/32` at `t = 1/32`, the shift `1/2` sends the
rounded outsider to node `-1`, just outside the host. -/
theorem gridIso_exceptional_shift :
    Erdos530Gap103.iso (gridIso true (1 / 32) (1 / 2)) ⌊16 * (1 / 32 : ℝ) + 1 / 2⌋ = -1 := by
  norm_num [gridIso, Erdos530Gap103.iso]

/-- For the same reflection at `t = 1/32`, the shift `1/4` sends the rounded outsider
to the host's left endpoint, node `0`. -/
theorem gridIso_regular_shift :
    Erdos530Gap103.iso (gridIso true (1 / 32) (1 / 4)) ⌊16 * (1 / 32 : ℝ) + 1 / 4⌋ = 0 := by
  norm_num [gridIso, Erdos530Gap103.iso]

/- ## The seed lower bound -/

/-- **Brief A3ac.** For every seed, centre and isometry, the reverse strict inequality
of (2) in §2–§3 follows by averaging the grid inequality over almost every rounding shift
using `integral_pos_off_point`. -/
theorem seed_lower_of_grid {P : Allocation} (hgrid : GridLower P) : SeedLower P := by
  intro ι S y w hw hy hmass t ht neg r hgt
  -- the rounded functional at shift `v`
  set F : ℝ → ℝ := fun v =>
    w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, gridWeight (⌊16 * y a + v⌋ - ⌊16 * y a' + v⌋) +
      2 * sCoef * w * ∑ a ∈ S, roundedScore P t (y a) neg r v with hF
  have hE1 : ∀ a, IntervalIntegrable (fun v : ℝ =>
      ∑ a' ∈ S, gridWeight (⌊16 * y a + v⌋ - ⌊16 * y a' + v⌋)) volume 0 1 := fun a =>
    intervalIntegrable_sum' S fun a' _ => (integral_gridWeight_floor (y a) (y a')).1
  have hE : IntervalIntegrable (fun v : ℝ =>
      ∑ a ∈ S, ∑ a' ∈ S, gridWeight (⌊16 * y a + v⌋ - ⌊16 * y a' + v⌋)) volume 0 1 :=
    intervalIntegrable_sum' S fun a _ => hE1 a
  have hR : IntervalIntegrable (fun v : ℝ =>
      ∑ a ∈ S, roundedScore P t (y a) neg r v) volume 0 1 :=
    intervalIntegrable_sum' S fun a _ => intervalIntegrable_roundedScore P t (y a) neg r 0 1
  have hFi : IntervalIntegrable F volume 0 1 := (hE.const_mul _).add (hR.const_mul _)
  have hFint : ∫ v in (0 : ℝ)..1, F v =
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S, score P t (y a) neg r := by
    rw [hF, intervalIntegral.integral_add (hE.const_mul _) (hR.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun a v => roundedScore P t (y a) neg r v)
        fun a _ => intervalIntegrable_roundedScore P t (y a) neg r 0 1,
      intervalIntegral.integral_finsetSum (f := fun a v =>
        ∑ a' ∈ S, gridWeight (⌊16 * y a + v⌋ - ⌊16 * y a' + v⌋)) fun a _ => hE1 a]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := fun a' v =>
      gridWeight (⌊16 * y a + v⌋ - ⌊16 * y a' + v⌋)) fun a' _ =>
      (integral_gridWeight_floor (y a) (y a')).1]
    exact Finset.sum_congr rfl fun a' _ => (integral_gridWeight_floor (y a) (y a')).2
  -- the pointwise grid inequality
  have hpt : ∀ v ∈ Set.Ioo (0 : ℝ) 1, v ≠ 1 - Int.fract (16 * t) →
      0 < F v - (32 + 2 / 1000) := by
    intro v hv hv0
    set J : ι → ℤ := fun a => ⌊16 * y a + v⌋ with hJdef
    have hJ : ∀ a ∈ S, J a ∈ Icc (0 : ℤ) 512 := fun a ha => by
      have h := hy a ha
      rw [mem_Icc]
      constructor
      · exact Int.floor_nonneg.mpr (by linarith [h.1, hv.1])
      · rw [← Int.lt_add_one_iff, Int.floor_lt]
        push_cast
        linarith [h.2, hv.2]
    have hi : ⌊16 * t + v⌋ ∈ Icc (0 : ℤ) 512 := by
      rw [mem_Icc]
      constructor
      · exact Int.floor_nonneg.mpr (by linarith [ht.1, hv.1])
      · rw [← Int.lt_add_one_iff, Int.floor_lt]
        push_cast
        linarith [ht.2, hv.2]
    have hnotint : neg = true → ((⌊16 * t + v⌋ : ℤ) : ℝ) ≠ 16 * t + v := by
      intro _ hEq
      apply hv0
      -- `fract (16t) + v` is an integer in `(0, 2)`
      have h1 : Int.fract (16 * t) + v = ((⌊16 * t + v⌋ - ⌊16 * t⌋ : ℤ) : ℝ) := by
        push_cast
        rw [hEq, Int.fract]
        ring
      have h2 : ⌊16 * t + v⌋ - ⌊16 * t⌋ = 1 := by
        have lo : (0 : ℝ) < ((⌊16 * t + v⌋ - ⌊16 * t⌋ : ℤ) : ℝ) := by
          rw [← h1]; linarith [Int.fract_nonneg (16 * t), hv.1]
        have hi' : ((⌊16 * t + v⌋ - ⌊16 * t⌋ : ℤ) : ℝ) < 2 := by
          rw [← h1]; linarith [Int.fract_lt_one (16 * t), hv.2]
        have lo' : (0 : ℤ) < ⌊16 * t + v⌋ - ⌊16 * t⌋ := by exact_mod_cast lo
        have hi'' : ⌊16 * t + v⌋ - ⌊16 * t⌋ < 2 := by exact_mod_cast hi'
        omega
      rw [h2] at h1
      push_cast at h1
      linarith
    have hgi := iso_gridIso_mem (v := v) neg hgt hnotint
    set u : ℤ → ℝ := fun j => w * ((S.filter fun a => J a = j).card : ℝ) with hu
    have hu0 : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ u j := fun j _ => mul_nonneg hw (Nat.cast_nonneg _)
    have hm : ∑ j ∈ Icc (0 : ℤ) 512, u j = S.card * w := by
      have h := sum_by_index S J hJ (fun _ => (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
      rw [h, Finset.sum_mul, hu]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have key := hgrid u hu0 (hm ▸ hmass) _ hi _ hgi
    have e1 : w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') =
        ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512, u j * u j' * gridWeight (j - j') := by
      have h1 : ∀ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') =
          ∑ j' ∈ Icc (0 : ℤ) 512, ((S.filter fun a' => J a' = j').card : ℝ) *
            gridWeight (J a - j') := fun a _ =>
        sum_by_index S J hJ (fun j' => gridWeight (J a - j'))
      rw [Finset.sum_congr rfl h1,
        sum_by_index S J hJ (fun j => ∑ j' ∈ Icc (0 : ℤ) 512,
          ((S.filter fun a' => J a' = j').card : ℝ) * gridWeight (j - j')),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [hu]; ring
    have e2 : 2 * sCoef * w *
        ∑ a ∈ S, nodeScore P ⌊16 * t + v⌋ (gridIso neg r v) (J a) =
          2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 512,
            u j * nodeScore P ⌊16 * t + v⌋ (gridIso neg r v) j := by
      rw [sum_by_index S J hJ (fun j => nodeScore P ⌊16 * t + v⌋ (gridIso neg r v) j),
        mul_assoc, Finset.mul_sum]
      refine congrArg (2 * sCoef * ·) (Finset.sum_congr rfl fun j _ => ?_)
      simp only [hu]; ring
    have hFv : F v = w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') +
        2 * sCoef * w * ∑ a ∈ S, nodeScore P ⌊16 * t + v⌋ (gridIso neg r v) (J a) := rfl
    rw [hFv, e1, e2]
    linarith only [key]
  have hpos := integral_pos_off_point (hFi.sub intervalIntegrable_const) _ hpt
  rw [intervalIntegral.integral_sub hFi intervalIntegrable_const, hFint,
    intervalIntegral.integral_const] at hpos
  simp only [sub_zero, one_smul] at hpos
  linarith only [hpos]

end

end ErdosSwarm.Erdos530Gap75
