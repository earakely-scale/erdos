import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap103.Rounding

/-!
# G5: inequality (6) for finite weighted atoms

`continuous_lower` derives `ContinuousLower` from the integer rows `RoundedLower`.
The kernels `W` and `V` are tents on the mesh `1/320` (`W_mesh`, `V_mesh`), so they
interpolate linearly on every mesh cell (`W_cell`, `V_cell`) and agree with `320 * kg` and
`320 * bg` at integer points (`W_int`, `V_int`). The center is first reflected to the
shorter arm and the image `isoR neg t` is written as a translation `z ↦ z + t'`, using the
symmetry `endpoint_symm` of the endpoint weight. One phase `v ∈ [0, 1)` then rounds the
center and every atom (`exists_shift_le_integral`, `integral_shiftStep_eq`). The endpoint
weights stay at the original coordinates: the rounded center weight is below the true one
(`centerWeight_le_endpoint`), and every image lies in the two mesh cells `[u, u + 2]` of a
common integer shift `l`, where the true endpoint weight is below the envelope
(`endpoint_le_envelope`).
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory
open ErdosSwarm.Erdos530Gap103 (isoR shiftStep shiftMeasure shiftStep_eq shiftStep_integrable
  integral_shiftStep_eq exists_shift_le_integral tent_cell)
open ErdosSwarm.Erdos530Gap96 (tent)

noncomputable section

/-! ## The two kernels on the mesh `1/320` -/

/-- `W` in mesh units: tents of half-widths `1` and `186`. -/
theorem W_mesh (s : ℝ) : W (s / 320) =
    100 * max 0 (1 - |s| / ((1 : ℤ) : ℝ)) + 110 / 93 * max 0 (1 - |s| / ((186 : ℤ) : ℝ)) := by
  have e1 : |s / 320| / (1 / 320) = |s| / ((1 : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 320)]; push_cast; ring
  have e2 : |s / 320| / (186 / 320) = |s| / ((186 : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 320)]; push_cast; ring
  unfold W tent
  rw [e1, e2]
  ring

/-- `min 79 (186 - |s|)⁺ = (186 - |s|)⁺ - (107 - |s|)⁺`, in tent form. -/
theorem V_mesh (s : ℝ) : V (s / 320) =
    110 / 93 * max 0 (1 - |s| / ((186 : ℤ) : ℝ)) -
      110 / 93 * (107 / 186) * max 0 (1 - |s| / ((107 : ℤ) : ℝ)) := by
  have e2 : |s / 320| / (186 / 320) = |s| / ((186 : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 320)]; push_cast; ring
  unfold V tent
  rw [e2]
  push_cast
  have ha := abs_nonneg s
  rcases le_or_gt |s| 107 with h1 | h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
      max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
      min_eq_left (by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith)]
    ring
  · rw [max_eq_left (b := 1 - |s| / 107) (by rw [sub_nonpos, one_le_div (by norm_num)]; linarith)]
    rcases le_or_gt |s| 186 with h2 | h2
    · rw [max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
        min_eq_right (by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          nlinarith)]
      ring
    · rw [max_eq_left (by rw [sub_nonpos, one_le_div (by norm_num)]; linarith)]
      norm_num

theorem W_cell (n : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    W ((n + δ) / 320) = (1 - δ) * W (n / 320) + δ * W ((n + 1) / 320) := by
  rw [W_mesh, W_mesh, W_mesh, tent_cell (by norm_num) n δ h0 h1,
    tent_cell (by norm_num) n δ h0 h1]
  ring

theorem V_cell (n : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    V ((n + δ) / 320) = (1 - δ) * V (n / 320) + δ * V ((n + 1) / 320) := by
  rw [V_mesh, V_mesh, V_mesh, tent_cell (by norm_num) n δ h0 h1,
    tent_cell (by norm_num) n δ h0 h1]
  ring

theorem W_nat (r : ℕ) : W ((r : ℝ) / 320) = 320 * kg r := by
  rw [W_mesh, abs_of_nonneg (Nat.cast_nonneg r), kg, kn, kernelDen]
  push_cast
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [max_eq_left (by rw [div_one]; linarith), Nat.sub_eq_zero_of_le hr]
    rcases le_or_gt r 186 with h2 | h2
    · have h2' : (r : ℝ) ≤ 186 := by exact_mod_cast h2
      rw [max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
        Nat.cast_sub h2]
      push_cast
      ring
    · have h2' : (186 : ℝ) < r := by exact_mod_cast h2
      rw [max_eq_left (by rw [sub_nonpos, one_le_div (by norm_num)]; linarith),
        Nat.sub_eq_zero_of_le h2.le]
      norm_num

theorem V_nat (r : ℕ) : V ((r : ℝ) / 320) = 320 * bg r := by
  rw [V_mesh, abs_of_nonneg (Nat.cast_nonneg r), bg, bn, kernelDen]
  rcases le_or_gt r 107 with h1 | h1
  · have h1' : (r : ℝ) ≤ 107 := by exact_mod_cast h1
    rw [min_eq_left (by omega : 79 ≤ 186 - r)]
    push_cast
    rw [max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
      max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith)]
    ring
  · have h1' : (107 : ℝ) < r := by exact_mod_cast h1
    rw [min_eq_right (by omega : 186 - r ≤ 79)]
    push_cast
    rw [max_eq_left (b := 1 - (r : ℝ) / 107)
      (by rw [sub_nonpos, one_le_div (by norm_num)]; linarith)]
    rcases le_or_gt r 186 with h2 | h2
    · have h2' : (r : ℝ) ≤ 186 := by exact_mod_cast h2
      rw [max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
        Nat.cast_sub h2]
      push_cast
      ring
    · have h2' : (186 : ℝ) < r := by exact_mod_cast h2
      rw [max_eq_left (by rw [sub_nonpos, one_le_div (by norm_num)]; linarith),
        Nat.sub_eq_zero_of_le h2.le]
      norm_num

theorem W_abs (x : ℝ) : W |x| = W x := by simp only [W, tent, abs_abs]
theorem V_abs (x : ℝ) : V |x| = V x := by simp only [V, tent, abs_abs]
theorem W_neg (x : ℝ) : W (-x) = W x := by simp only [W, tent, abs_neg]
theorem V_neg (x : ℝ) : V (-x) = V x := by simp only [V, tent, abs_neg]

private theorem natAbs_div (d : ℤ) : |(d : ℝ) / 320| = ((d.natAbs : ℕ) : ℝ) / 320 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 320), Nat.cast_natAbs, Int.cast_abs]

theorem W_int (d : ℤ) : W ((d : ℝ) / 320) = 320 * kg d.natAbs := by
  rw [← W_abs, natAbs_div, W_nat]

theorem V_int (d : ℤ) : V ((d : ℝ) / 320) = 320 * bg d.natAbs := by
  rw [← V_abs, natAbs_div, V_nat]

/-! ## Endpoint weights against the grid pulses -/

theorem endpoint_symm (R x : ℝ) : endpoint R (R - x) = endpoint R x := by
  unfold endpoint
  have e : R - (R - x) = x := by ring
  rw [e, min_comm]
  by_cases h : 0 ≤ x ∧ x ≤ R
  · rw [if_pos ⟨by linarith [h.2], by linarith [h.1]⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩), if_neg h]

theorem endpoint_nonneg (R x : ℝ) : 0 ≤ endpoint R x := by
  unfold endpoint; split_ifs <;> positivity

/-- Pulse value inside its support. -/
private theorem pulse_cast {u : ℤ} (h1 : -2 ≤ u) (h2 : u < 82) :
    (pulse u : ℝ) = (min 82 (82 - (u : ℝ))) ^ 2 := by
  have ht : (((82 - u).toNat : ℕ) : ℝ) = 82 - (u : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  unfold pulse
  rw [if_pos ⟨h1, h2⟩]
  push_cast
  rw [ht]

/-- A point within two mesh steps to the right of `u` is under the pulse at `u`. -/
theorem sq_le_pulse (u : ℤ) {Y : ℝ} (h0 : 0 ≤ Y) (hu : (u : ℝ) ≤ Y) (hu2 : Y ≤ u + 2) :
    (max 0 (1 - Y / 82)) ^ 2 ≤ (pulse u : ℝ) / 82 ^ 2 := by
  rcases le_or_gt 82 Y with hY | hY
  · rw [max_eq_left (by rw [sub_nonpos, one_le_div (by norm_num)]; linarith)]
    norm_num
    positivity
  · have h1 : -2 ≤ u := by
      have : (-2 : ℝ) ≤ u := by linarith
      exact_mod_cast this
    have h2 : u < 82 := by
      have : (u : ℝ) < 82 := by linarith
      exact_mod_cast this
    rw [pulse_cast h1 h2, max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith),
      ← div_pow]
    apply pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith)
    rw [le_div_iff₀ (by norm_num)]
    exact le_min (by linarith) (by linarith)

/-- The endpoint weight at a point of the mesh cell pair `[u, u + 2]` is below the envelope
at `u`. -/
theorem endpoint_le_envelope (n : ℕ) (u : ℤ) {x : ℝ} (h1 : (u : ℝ) ≤ 320 * x)
    (h2 : 320 * x ≤ u + 2) : endpoint ((n : ℝ) / 320) x ≤ (envelope n u : ℝ) / 82 ^ 2 := by
  have hE : (envelope n u : ℝ) / 82 ^ 2 =
      (pulse u : ℝ) / 82 ^ 2 + (pulse ((n : ℤ) - u - 2) : ℝ) / 82 ^ 2 := by
    rw [envelope]; push_cast; ring
  have hp0 : ∀ v : ℤ, 0 ≤ (pulse v : ℝ) / 82 ^ 2 := fun v => by positivity
  rw [hE]
  unfold endpoint
  split_ifs with hx
  · rcases le_total x ((n : ℝ) / 320 - x) with hm | hm
    · rw [min_eq_left hm]
      have e : 320 * x / 82 = (320 * x) / 82 := rfl
      have := sq_le_pulse u (Y := 320 * x) (by linarith [hx.1]) h1 h2
      linarith [hp0 ((n : ℤ) - u - 2)]
    · rw [min_eq_right hm]
      have e : 320 * ((n : ℝ) / 320 - x) = (n : ℝ) - 320 * x := by ring
      rw [e]
      have := sq_le_pulse ((n : ℤ) - u - 2) (Y := (n : ℝ) - 320 * x)
        (by linarith [hx.2]) (by push_cast; linarith) (by push_cast; linarith)
      linarith [hp0 u]
  · linarith [hp0 u, hp0 ((n : ℤ) - u - 2)]

/-- The rounded center's weight is below the true endpoint weight on the shorter arm. -/
theorem centerWeight_le_endpoint (n : ℕ) {y v : ℝ} (hy0 : 0 ≤ y) (hy : 320 * y ≤ (n : ℝ) / 2)
    (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    centerWeight (⌊320 * y + v⌋.toNat) ≤ endpoint ((n : ℝ) / 320) y := by
  have hf0 : 0 ≤ ⌊320 * y + v⌋ := Int.floor_nonneg.mpr (by linarith [hv.1])
  have hfi : ((⌊320 * y + v⌋.toNat : ℕ) : ℝ) = (⌊320 * y + v⌋ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hf0]
  have hfl : 320 * y + v - 1 < (⌊320 * y + v⌋ : ℝ) := Int.sub_one_lt_floor _
  set i := ⌊320 * y + v⌋.toNat with hi
  unfold endpoint centerWeight
  rw [if_pos ⟨hy0, by linarith⟩, min_eq_left (by linarith)]
  rcases le_or_gt 81 i with h81 | h81
  · rw [Nat.sub_eq_zero_of_le h81]; norm_num
  · rw [Nat.cast_sub h81.le, ← div_pow]
    push_cast
    have h81' : (i : ℝ) < 81 := by exact_mod_cast h81
    apply pow_le_pow_left₀ (div_nonneg (by linarith) (by norm_num))
    refine le_trans ?_ (le_max_right _ _)
    rw [div_le_iff₀ (by norm_num)]
    linarith [hv.1]

/-! ## One common phase for the center and all atoms -/

private theorem dist_natAbs (p q : ℕ) : Nat.dist p q = ((p : ℤ) - q).natAbs := by
  unfold Nat.dist; omega

/-- Charges collected at their nodes. -/
private theorem sum_fiber {n : ℕ} (S : Finset ℕ) (J : ℕ → Nodes n) (m : ℕ → ℝ)
    (F : Nodes n → ℝ) :
    ∑ j, (∑ a ∈ S with J a = j, m a) * F j = ∑ a ∈ S, m a * F (J a) := by
  rw [← Finset.sum_fiberwise S J (fun a => m a * F (J a))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

/-- (6) when the center lies on the left half, with the image written as a translation. -/
theorem continuous_lower_half (hg : RoundedLower) {n : ℕ} (hn : 320 ≤ n) (h4 : 4 ∣ n)
    {R : ℝ} (hR : R = (n : ℝ) / 320)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : 320 * y ≤ (n : ℝ) / 2) (t : ℝ) (S : Finset ℕ)
    (z mass : ℕ → ℝ) (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 R) (hm : ∀ j ∈ S, 0 ≤ mass j) :
    2 * (∑ j ∈ S, mass j) - R + beta ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * (W (z j - y) + V (z j - y) * (endpoint R y - endpoint R (z j + t))) := by
  let fW : ℤ → ℝ := fun d => W ((d : ℝ) / 320)
  let fV : ℤ → ℝ := fun d => V ((d : ℝ) / 320)
  have IW : ∀ x x' : ℝ, ∫ v, shiftStep fW x x' v ∂shiftMeasure = W ((x - x') / 320) :=
    fun x x' => integral_shiftStep_eq (h := fun s => W (s / 320))
      (fun n δ h0 h1 => W_cell n δ h0 h1) x x'
  have IV : ∀ x x' : ℝ, ∫ v, shiftStep fV x x' v ∂shiftMeasure = V ((x - x') / 320) :=
    fun x x' => integral_shiftStep_eq (h := fun s => V (s / 320))
      (fun n δ h0 h1 => V_cell n δ h0 h1) x x'
  have e320 : ∀ a b : ℝ, (320 * a - 320 * b) / 320 = a - b := fun a b => by ring
  let G1 : ℝ → ℝ := fun v =>
    ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * shiftStep fW (320 * z j) (320 * z k) v
  let G2 : ℝ → ℝ := fun v =>
    ∑ j ∈ S, mass j * (shiftStep fW (320 * z j) (320 * y) v +
      (endpoint R y - endpoint R (z j + t)) * shiftStep fV (320 * z j) (320 * y) v)
  have i1 : Integrable G1 shiftMeasure :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (shiftStep_integrable _ _ _).const_mul _
  have k2 : ∀ j ∈ S, Integrable (fun v => mass j * (shiftStep fW (320 * z j) (320 * y) v +
      (endpoint R y - endpoint R (z j + t)) * shiftStep fV (320 * z j) (320 * y) v))
      shiftMeasure := fun j _ =>
    ((shiftStep_integrable _ _ _).add ((shiftStep_integrable _ _ _).const_mul _)).const_mul _
  have i2 : Integrable G2 shiftMeasure := integrable_finsetSum _ k2
  have I1 : ∫ v, G1 v ∂shiftMeasure = ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (shiftStep_integrable _ _ _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (shiftStep_integrable _ _ _).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, IW, e320]
  have I2 : ∫ v, G2 v ∂shiftMeasure = ∑ j ∈ S, mass j * (W (z j - y) + V (z j - y) *
      (endpoint R y - endpoint R (z j + t))) := by
    rw [integral_finsetSum _ k2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_add (shiftStep_integrable _ _ _)
      ((shiftStep_integrable _ _ _).const_mul _), integral_const_mul, IW, IV, e320]
    ring
  have iG : Integrable (fun v => G1 v + G2 v) shiftMeasure := i1.add i2
  obtain ⟨v, hv, hle0⟩ := exists_shift_le_integral iG
  have hle : G1 v + G2 v ≤ ∫ v, G1 v ∂shiftMeasure + ∫ v, G2 v ∂shiftMeasure := by
    rw [← integral_add i1 i2]; exact hle0
  rw [I1, I2] at hle
  -- the grid data at the phase `v`
  have hv0 := hv.1
  have hv1 := hv.2
  have hnR : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 :=
    Nat.cast_div (dvd_trans (by norm_num) h4) (by norm_num)
  have hI0 : 0 ≤ ⌊320 * y + v⌋ := Int.floor_nonneg.mpr (by linarith)
  have hI1 : ⌊320 * y + v⌋ ≤ ((n / 2 : ℕ) : ℤ) := by
    have : ⌊320 * y + v⌋ < ((n / 2 : ℕ) : ℤ) + 1 := Int.floor_lt.mpr (by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, hnR]; linarith)
    omega
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊320 * y + v⌋.toNat := ⟨_, rfl⟩
  have hiI : (i : ℤ) = ⌊320 * y + v⌋ := by rw [hi]; exact Int.toNat_of_nonneg hI0
  have h2i : 2 * i ≤ n := by omega
  obtain ⟨JN, hJN⟩ : ∃ JN : ℕ → Nodes n, ∀ a ∈ S, ((JN a).val : ℤ) = ⌊320 * z a + v⌋ := by
    refine ⟨fun a => ⟨min (⌊320 * z a + v⌋).toNat n, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun a ha => ?_⟩
    have h0 : 0 ≤ ⌊320 * z a + v⌋ := Int.floor_nonneg.mpr (by linarith [(hz a ha).1])
    have h1 : ⌊320 * z a + v⌋ < (n : ℤ) + 1 := Int.floor_lt.mpr (by
      push_cast
      have := (hz a ha).2
      rw [hR] at this
      linarith)
    simp only
    omega
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = ⌊320 * t - v⌋ := ⟨_, rfl⟩
  obtain ⟨zg, hzg0, hzgF⟩ : ∃ zg : Nodes n → ℝ, (∀ j, 0 ≤ zg j) ∧
      ∀ F : Nodes n → ℝ, ∑ j, zg j * F j = 320 * ∑ a ∈ S, mass a * F (JN a) := by
    refine ⟨fun j => 320 * ∑ a ∈ S with JN a = j, mass a, fun j => mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a ha => hm a (Finset.mem_filter.mp ha).1), fun F => ?_⟩
    calc ∑ j, (320 * ∑ a ∈ S with JN a = j, mass a) * F j =
          ∑ j, (∑ a ∈ S with JN a = j, mass a) * (320 * F j) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a ∈ S, mass a * (320 * F (JN a)) := sum_fiber S JN mass _
      _ = 320 * ∑ a ∈ S, mass a * F (JN a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have hRL := hg n i hn h4 h2i l zg hzg0
  have hA1 : ∑ j, zg j = 320 * ∑ a ∈ S, mass a := by
    have := hzgF (fun _ => 1); simpa using this
  have hpot : ∀ j : Nodes n, pot zg j =
      320 * ∑ b ∈ S, mass b * kg (Nat.dist j.val (JN b).val) := by
    intro j
    rw [pot]
    calc ∑ k, kg (Nat.dist j.val k.val) * zg k = ∑ k, zg k * kg (Nat.dist j.val k.val) :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := hzgF _
  have hA2 : ∑ j, zg j * pot zg j = 320 * ∑ a ∈ S, mass a *
      (320 * ∑ b ∈ S, mass b * kg (Nat.dist (JN a).val (JN b).val)) := by
    rw [hzgF (pot zg)]
    simp only [hpot]
  have hA3 : ∑ j, zg j * (kg (Nat.dist j.val i) + centerWeight i * bg (Nat.dist j.val i) -
      shiftWeight i j l) = 320 * ∑ a ∈ S, mass a * (kg (Nat.dist (JN a).val i) +
        centerWeight i * bg (Nat.dist (JN a).val i) - shiftWeight i (JN a) l) := hzgF _
  rw [hA1, hA2, hA3] at hRL
  -- pointwise comparison at the phase `v`
  have P1 : ∀ a ∈ S, ∀ b ∈ S, 320 * kg (Nat.dist (JN a).val (JN b).val) =
      shiftStep fW (320 * z a) (320 * z b) v := by
    intro a ha b hb
    rw [← shiftStep_eq fW _ _ hv, dist_natAbs, hJN a ha, hJN b hb]
    exact (W_int _).symm
  have P2 : ∀ a ∈ S, 320 * kg (Nat.dist (JN a).val i) =
      shiftStep fW (320 * z a) (320 * y) v := by
    intro a ha
    rw [← shiftStep_eq fW _ _ hv, dist_natAbs, hJN a ha, hiI]
    exact (W_int _).symm
  have P2V : ∀ a ∈ S, 320 * bg (Nat.dist (JN a).val i) =
      shiftStep fV (320 * z a) (320 * y) v := by
    intro a ha
    rw [← shiftStep_eq fV _ _ hv, dist_natAbs, hJN a ha, hiI]
    exact (V_int _).symm
  have hbg : ∀ r, 0 ≤ bg r := fun r => by unfold bg; positivity
  have hcw : centerWeight i ≤ endpoint R y := by
    rw [hi, hR]; exact centerWeight_le_endpoint n hy0 hy hv
  have P3 : ∀ a ∈ S, 320 * (centerWeight i * bg (Nat.dist (JN a).val i)) ≤
      endpoint R y * shiftStep fV (320 * z a) (320 * y) v := by
    intro a ha
    rw [← P2V a ha]
    calc 320 * (centerWeight i * bg (Nat.dist (JN a).val i)) =
          centerWeight i * (320 * bg (Nat.dist (JN a).val i)) := by ring
      _ ≤ endpoint R y * (320 * bg (Nat.dist (JN a).val i)) :=
          mul_le_mul_of_nonneg_right hcw (by linarith [hbg (Nat.dist (JN a).val i)])
  have P4 : ∀ a ∈ S, endpoint R (z a + t) * shiftStep fV (320 * z a) (320 * y) v ≤
      320 * shiftWeight i (JN a) l := by
    intro a ha
    rw [← P2V a ha, shiftWeight, hJN a ha]
    have f1 := Int.floor_le (320 * z a + v)
    have f2 := Int.lt_floor_add_one (320 * z a + v)
    have f3 := Int.floor_le (320 * t - v)
    have f4 := Int.lt_floor_add_one (320 * t - v)
    rw [← hl] at f3 f4
    have he := endpoint_le_envelope n (⌊320 * z a + v⌋ + l) (x := z a + t)
      (by push_cast; linarith) (by push_cast; linarith)
    rw [← hR] at he
    calc endpoint R (z a + t) * (320 * bg (Nat.dist (JN a).val i)) ≤
          (envelope n (⌊320 * z a + v⌋ + l) : ℝ) / 82 ^ 2 *
            (320 * bg (Nat.dist (JN a).val i)) :=
          mul_le_mul_of_nonneg_right he (by linarith [hbg (Nat.dist (JN a).val i)])
      _ = 320 * (bg (Nat.dist (JN a).val i) *
            (envelope n (⌊320 * z a + v⌋ + l) : ℝ) / 82 ^ 2) := by ring
  have T1 : ∑ a ∈ S, mass a * (320 * ∑ b ∈ S, mass b * kg (Nat.dist (JN a).val (JN b).val)) =
      G1 v := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← P1 a ha b hb]
    ring
  have T2 : 320 * ∑ a ∈ S, mass a * (kg (Nat.dist (JN a).val i) +
      centerWeight i * bg (Nat.dist (JN a).val i) - shiftWeight i (JN a) l) ≤ G2 v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have inner : 320 * (kg (Nat.dist (JN a).val i) +
        centerWeight i * bg (Nat.dist (JN a).val i) - shiftWeight i (JN a) l) ≤
        shiftStep fW (320 * z a) (320 * y) v +
          (endpoint R y - endpoint R (z a + t)) * shiftStep fV (320 * z a) (320 * y) v := by
      have := P2 a ha
      have := P3 a ha
      have := P4 a ha
      nlinarith
    have := mul_le_mul_of_nonneg_left inner (hm a ha)
    linarith
  linarith

/-- G5. Inequality (6) for finite weighted atoms: reflect the center to the shorter arm, write
the image as a translation, and round the center and all atoms with one common phase. -/
theorem continuous_lower (_hg : RoundedLower) : ContinuousLower := by
  intro n hn h4 R y hy neg t S z mass hz hm
  have hR : R = (n : ℝ) / 320 := rfl
  simp only [score]
  rcases le_or_gt (320 * y) ((n : ℝ) / 2) with hA | hA
  · obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = if neg then R - t else t := ⟨_, rfl⟩
    have himg : ∀ j, endpoint R (isoR neg t (z j)) = endpoint R (z j + t') := by
      intro j
      cases neg
      · have e : t' = t := by simpa using ht'
        rw [e]; simp [isoR]
      · have e : t' = R - t := by simpa using ht'
        rw [e, ← endpoint_symm R (isoR true t (z j))]
        simp only [isoR, if_true]
        congr 1; ring
    simp only [himg]
    exact continuous_lower_half _hg hn h4 hR hy.1 hA t' S z mass hz hm
  · obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = if neg then t - R else -t := ⟨_, rfl⟩
    have hy0 : 0 ≤ R - y := by linarith [hy.2]
    have hy1 : 320 * (R - y) ≤ (n : ℝ) / 2 := by rw [hR]; linarith
    have hz' : ∀ j ∈ S, R - z j ∈ Set.Icc 0 R := fun j hj =>
      ⟨by linarith [(hz j hj).2], by linarith [(hz j hj).1]⟩
    have h := continuous_lower_half _hg hn h4 hR hy0 hy1 t' S (fun j => R - z j) mass hz' hm
    have e1 : ∀ j k, W (R - z j - (R - z k)) = W (z j - z k) := fun j k => by
      rw [show R - z j - (R - z k) = -(z j - z k) by ring, W_neg]
    have e2 : ∀ j, W (R - z j - (R - y)) = W (z j - y) := fun j => by
      rw [show R - z j - (R - y) = -(z j - y) by ring, W_neg]
    have e3 : ∀ j, V (R - z j - (R - y)) = V (z j - y) := fun j => by
      rw [show R - z j - (R - y) = -(z j - y) by ring, V_neg]
    have e4 : endpoint R (R - y) = endpoint R y := endpoint_symm R y
    have e5 : ∀ j, endpoint R (R - z j + t') = endpoint R (isoR neg t (z j)) := by
      intro j
      cases neg
      · have e : t' = -t := by simpa using ht'
        rw [e, show R - z j + -t = R - (z j + t) by ring, endpoint_symm]
        simp [isoR]
      · have e : t' = t - R := by simpa using ht'
        rw [e]
        simp only [isoR, if_true]
        congr 1; ring
    simp only [e1, e2, e3, e4, e5] at h
    exact h

end

end ErdosSwarm.Erdos530Gap94
