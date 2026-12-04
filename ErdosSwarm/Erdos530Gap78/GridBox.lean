import ErdosSwarm.Erdos530Gap78.Rounding
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Box witnesses for the 77/78 grid

On the grid of mesh 1/24, the broad tent counts the overlap of two length-120
windows. In the units of the integer certificate, 6000 times the grid matrix
is therefore seven times the Gram matrix of the windows, plus 43200 times the
identity. The box witness gives a supporting inequality by completing one
square for each window and one for each diagonal entry.

The integer normalization and the box certificate are equations (1)–(3) of
`experiments/erdos530/grid-certificate-78/NOTES.md`. The cover refines the
one-step container argument of Phal and Gemini, §4.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

noncomputable section

theorem cast_box_sub78 (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

/-- The entries of the length-120 box matrix. -/
def boxEntry78 (v j : ℕ) : ℝ := if v ∈ Ico j (j + 120) then 1 else 0

/-- A window of 8n rows beginning partway through a constant block. The
overlapping part of each of two consecutive blocks gives the interpolation
between the tabulated knot sums. -/
theorem sum_box_blocks78 (H : ℕ → ℕ) (j n : ℕ) :
    ∑ r ∈ range (8 * n), H ((j + r) / 8) =
      (8 - j % 8) * (∑ k ∈ range n, H (j / 8 + k)) +
        j % 8 * (∑ k ∈ range n, H (j / 8 + k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hpiece : ∑ r ∈ range 8, H ((j + (8 * n + r)) / 8) =
        (8 - j % 8) * H (j / 8 + n) + (j % 8) * H (j / 8 + n + 1) := by
      let f r := H ((j + (8 * n + r)) / 8)
      have he : 8 - j % 8 + j % 8 = 8 := by omega
      have h₁ : ∑ r ∈ range (8 - j % 8), f r = (8 - j % 8) * H (j / 8 + n) := by
        calc _ = ∑ _r ∈ range (8 - j % 8), H (j / 8 + n) := by
               refine sum_congr rfl fun r hr => congrArg H ?_
               have := mem_range.mp hr
               omega
          _ = _ := by simp
      have h₂ : ∑ r ∈ range (j % 8), f (8 - j % 8 + r) = (j % 8) * H (j / 8 + n + 1) := by
        calc _ = ∑ _r ∈ range (j % 8), H (j / 8 + n + 1) := by
               refine sum_congr rfl fun r hr => congrArg H ?_
               have := mem_range.mp hr
               omega
          _ = _ := by simp
      change ∑ r ∈ range 8, f r = _
      conv_lhs => rw [← he, sum_range_add]
      rw [h₁, h₂]
    rw [hpiece, sum_range_succ _ n, sum_range_succ _ n]
    ring

/-- The checked interpolation at j = 8q + r equals the full 120-row sum. -/
theorem window_box_blocks78 (H : ℕ → ℕ) (j : ℕ) :
    ∑ v ∈ Ico j (j + 120), H (v / 8) =
      (8 - j % 8) * (∑ k ∈ range 15, H (j / 8 + k)) +
        j % 8 * (∑ k ∈ range 15, H (j / 8 + k + 1)) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_box_blocks78 H j 15

/-- The 111 box heights each occupy eight rows. -/
theorem norm_box_blocks78 (H : ℕ → ℕ) :
    ∑ v ∈ range 888, H (v / 8) ^ 2 = 8 * ∑ k ∈ range 111, H k ^ 2 := by
  simpa using sum_box_blocks78 (fun k => H k ^ 2) 0 111

/-- A column of the box matrix selects exactly the window starting at its node. -/
theorem sum_boxEntry78 {j : ℕ} (hj : j < 769) (h : ℕ → ℝ) :
    ∑ v ∈ range 888, boxEntry78 v j * h v = ∑ v ∈ Ico j (j + 120), h v := by
  simp only [boxEntry78, ite_mul, one_mul, zero_mul, sum_ite_mem]
  have hsub : Ico j (j + 120) ⊆ range 888 := by
    intro v hv
    exact mem_range.mpr (by have := (mem_Ico.mp hv).2; omega)
  rw [inter_eq_right.mpr hsub]

/-- The grid kernel in the integer units of the certificate. -/
theorem gridWeight_scaled78 (t : ℤ) :
    6000 * gridWeight t = 7 * max 0 (120 - |(t : ℝ)|) + (if t = 0 then 43200 else 0) := by
  unfold gridWeight kernel
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  by_cases ht : t = 0
  · subst t
    norm_num
  · have hgap : 1 ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs ht
    rw [if_neg ht, max_eq_left (show 1 - 24 * (|(t : ℝ)| / 24) ≤ 0 by linarith)]
    by_cases hd : |(t : ℝ)| ≤ 120
    · rw [max_eq_right (by linarith : 0 ≤ 1 - |(t : ℝ)| / 24 / 5),
        max_eq_right (by linarith : 0 ≤ 120 - |(t : ℝ)|)]
      ring
    · rw [max_eq_left (by linarith : 1 - |(t : ℝ)| / 24 / 5 ≤ 0),
        max_eq_left (by linarith : 120 - |(t : ℝ)| ≤ 0)]
      ring

theorem gridWeight_nat78 (t : ℤ) :
    ((7 * (120 - t.natAbs) + if t = 0 then 43200 else 0 : ℕ) : ℝ) = 6000 * gridWeight t := by
  rw [gridWeight_scaled78, Nat.cast_add, Nat.cast_mul, cast_box_sub78, Nat.cast_natAbs, Int.cast_abs]
  split_ifs <;> norm_num

/-- The wide tent counts overlapping rows, and the narrow tent is diagonal. -/
theorem gridWeight_box78 {j k : ℕ} (hj : j < 769) :
    6000 * gridWeight ((j : ℤ) - k) =
      7 * ∑ v ∈ range 888, boxEntry78 v j * boxEntry78 v k +
        (if j = k then 43200 else 0) := by
  have hoverlap : ∑ v ∈ range 888, boxEntry78 v j * boxEntry78 v k =
      ((min j k + 120 - max j k : ℕ) : ℝ) := by
    rw [sum_boxEntry78 hj]
    simp only [boxEntry78, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    have hi : Ico j (j + 120) ∩ Ico k (k + 120) = Ico (max j k) (min j k + 120) := by
      ext v
      simp only [mem_inter, mem_Ico]
      omega
    rw [hi, Nat.card_Ico]
  have hcast : ((min j k + 120 - max j k : ℕ) : ℝ) = max 0 (120 - |(j : ℝ) - k|) := by
    have h : ((min j k + 120 - max j k : ℕ) : ℤ) = max 0 (120 - |(j : ℤ) - k|) := by
      rcases le_total (j : ℤ) k with h | h
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega
    exact_mod_cast h
  simp [gridWeight_scaled78, hoverlap, hcast, sub_eq_zero]

/-- The grid energy as a sum of window squares and diagonal squares. -/
theorem gridEnergy_box78 (u : ℕ → ℝ) :
    6000 * ∑ j ∈ range 769, ∑ k ∈ range 769, u j * u k * gridWeight ((j : ℤ) - k) =
      7 * ∑ v ∈ range 888, (∑ j ∈ range 769, boxEntry78 v j * u j) ^ 2 +
      43200 * ∑ j ∈ range 769, u j ^ 2 := by
  have hgram : ∑ v ∈ range 888, (∑ j ∈ range 769, boxEntry78 v j * u j) ^ 2 =
      ∑ j ∈ range 769, ∑ k ∈ range 769,
        u j * u k * ∑ v ∈ range 888, boxEntry78 v j * boxEntry78 v k := by
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring
  have hdiag : ∑ j ∈ range 769, ∑ k ∈ range 769, u j * u k * (if j = k then 43200 else 0) =
      43200 * ∑ j ∈ range 769, u j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, if_pos hj]
    ring
  rw [hgram, ← hdiag]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
  have h := gridWeight_box78 (k := k) (mem_range.mp hj)
  simp only [← mul_sum]
  linear_combination u j * u k * h

/-- Completing both the window squares and the diagonal squares. The identity
also applies to signed vectors, including an ordinary supporting-plane charge. -/
theorem box_square_identity78 (u H R : ℕ → ℝ) :
    43200 * (6000 * ∑ j ∈ range 769, ∑ k ∈ range 769,
      u j * u k * gridWeight ((j : ℤ) - k)) +
      7 * 43200 * (∑ v ∈ range 888, H v ^ 2) + (∑ j ∈ range 769, R j ^ 2) -
      2 * 43200 * (∑ j ∈ range 769, u j * (7 * (∑ v ∈ Ico j (j + 120), H v) + R j)) =
    7 * 43200 * (∑ v ∈ range 888, ((∑ j ∈ range 769, boxEntry78 v j * u j) - H v) ^ 2) +
      ∑ j ∈ range 769, (43200 * u j - R j) ^ 2 := by
  let b v := ∑ j ∈ range 769, boxEntry78 v j * u j
  let h j := ∑ v ∈ Ico j (j + 120), H v
  have hdot : ∑ j ∈ range 769, u j * h j = ∑ v ∈ range 888, b v * H v := by
    calc ∑ j ∈ range 769, u j * h j =
        ∑ j ∈ range 769, ∑ v ∈ range 888, boxEntry78 v j * u j * H v := by
          refine sum_congr rfl fun j hj => ?_
          rw [show h j = _ from (sum_boxEntry78 (mem_range.mp hj) H).symm, mul_sum]
          exact sum_congr rfl fun v _ => by ring
      _ = _ := by simp only [b, sum_mul]; rw [sum_comm]
  have hb : ∑ v ∈ range 888, (b v - H v) ^ 2 =
      (∑ v ∈ range 888, b v ^ 2) - 2 * (∑ v ∈ range 888, b v * H v) + ∑ v ∈ range 888, H v ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hd : ∑ j ∈ range 769, (43200 * u j - R j) ^ 2 =
      43200 ^ 2 * (∑ j ∈ range 769, u j ^ 2) - 2 * 43200 * (∑ j ∈ range 769, u j * R j) +
      ∑ j ∈ range 769, R j ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hc : (∑ j ∈ range 769, u j * (7 * h j + R j)) =
      7 * (∑ j ∈ range 769, u j * h j) + ∑ j ∈ range 769, u j * R j := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [gridEnergy_box78, hd]
  change _ + _ + _ - 2 * 43200 * (∑ j ∈ range 769, u j * (7 * h j + R j)) =
    7 * 43200 * (∑ v ∈ range 888, (b v - H v) ^ 2) + _
  rw [hb, hc, hdot]
  dsimp only [b]
  ring

/-- The two completed squares give the lower bound in the units of the integer
certificate. Here the input mass is scaled by 1024 and the scores by 6000 · 1024.
An upper bound on the sum of squared residuals thus suffices for every such mass. -/
theorem box_witness_lower78 (u H Z : ℕ → ℝ) (L : ℝ)
    (hu : ∀ j ∈ range 769, 0 ≤ u j) :
    2 * 43200 * L * (∑ j ∈ range 769, u j) ≤
      7 * 43200 * (∑ v ∈ range 888, H v ^ 2) +
      (∑ j ∈ range 769,
        max 0 (L - 7 * (∑ v ∈ Ico j (j + 120), H v) - Z j) ^ 2) +
      43200 * (6000 * (∑ j ∈ range 769, ∑ k ∈ range 769,
        u j * u k * gridWeight ((j : ℤ) - k)) + 2 * ∑ j ∈ range 769, u j * Z j) := by
  let R j := max 0 (L - 7 * (∑ v ∈ Ico j (j + 120), H v) - Z j)
  have hid := box_square_identity78 u H R
  have hlev : L * (∑ j ∈ range 769, u j) ≤
      (∑ j ∈ range 769, u j * (7 * (∑ v ∈ Ico j (j + 120), H v) + R j)) +
      ∑ j ∈ range 769, u j * Z j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h := mul_le_mul_of_nonneg_left
      (le_max_right 0 (L - 7 * (∑ v ∈ Ico j (j + 120), H v) - Z j)) (hu j hj)
    dsimp only [R]
    linarith only [h]
  have hw := sum_nonneg (s := range 888) fun v _ =>
    sq_nonneg ((∑ j ∈ range 769, boxEntry78 v j * u j) - H v)
  have hd := sum_nonneg (s := range 769) fun j _ => sq_nonneg (43200 * u j - R j)
  change _ ≤ _ + (∑ j ∈ range 769, R j ^ 2) + _
  linarith only [hlev, hid, hw, hd]

private theorem matrix_apply_range78 {n : ℕ} (g : ℕ → ℕ → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    Matrix.mulVecLin (m := Fin n) (n := Fin n) (fun a b => g a.val b.val) x j =
      ∑ k ∈ range n, g j.val k * (if h : k < n then x ⟨k, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ k : Fin n, g j.val k.val * x k) = _
  exact sum_congr rfl fun k _ => by simp [k.isLt]

/-- The diagonal spike makes the grid matrix invertible on the host nodes. -/
private theorem grid_solve78 (v : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, ∀ j ∈ range 769,
      6000 * (∑ k ∈ range 769, gridWeight ((j : ℤ) - k) * a k) = v j := by
  let G : Matrix (Fin 769) (Fin 769) ℝ :=
    fun j k => 6000 * gridWeight ((j.val : ℤ) - k.val)
  let extend (x : Fin 769 → ℝ) (j : ℕ) := if h : j < 769 then x ⟨j, h⟩ else 0
  have happly (x : Fin 769 → ℝ) (j : Fin 769) : G.mulVecLin x j =
      6000 * ∑ k ∈ range 769, gridWeight ((j.val : ℤ) - k) * extend x k := by
    have h := matrix_apply_range78 (fun a b => 6000 * gridWeight ((a : ℤ) - b)) x j
    change _ = ∑ k ∈ range 769, (6000 * gridWeight ((j.val : ℤ) - k)) * extend x k at h
    rw [h, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hinj : Function.Injective G.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hzero : 6000 * ∑ j ∈ range 769, ∑ k ∈ range 769,
        extend x j * extend x k * gridWeight ((j : ℤ) - k) = 0 := by
      rw [mul_sum]
      refine sum_eq_zero fun j hj => ?_
      have hj' := mem_range.mp hj
      have h := (happly x ⟨j, hj'⟩).symm.trans (congrFun hx ⟨j, hj'⟩)
      calc _ = extend x j * (6000 * ∑ k ∈ range 769, gridWeight ((j : ℤ) - k) * extend x k) := by
              simp only [mul_sum]
              exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h]; simp
    have hG := gridEnergy_box78 (extend x)
    have hb := sum_nonneg (s := range 888) fun v _ =>
      sq_nonneg (∑ j ∈ range 769, boxEntry78 v j * extend x j)
    funext j
    have hsq : extend x j ^ 2 ≤ ∑ k ∈ range 769, extend x k ^ 2 :=
      single_le_sum (fun k _ => sq_nonneg (extend x k)) (mem_range.mpr j.isLt)
    have h : extend x j = 0 := by nlinarith only [hzero, hG, hb, hsq, sq_nonneg (extend x j)]
    simpa [extend, j.isLt] using h
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hinj (fun j : Fin 769 => v j)
  exact ⟨extend a, fun j hj => (happly a ⟨j, mem_range.mp hj⟩).symm.trans (congrFun ha _)⟩

/-- The same witness gives an ordinary charge vector a. In the scaled units
of the checker its potential plus Z is at least L, and its energy costs at
most the certified window and diagonal squares. -/
theorem exists_box_supporting_plane78 (H Z : ℕ → ℝ) (L : ℝ) :
    ∃ a : ℕ → ℝ,
      (∀ j ∈ range 769, L ≤ Z j + 6000 * ∑ k ∈ range 769, gridWeight ((j : ℤ) - k) * a k) ∧
      43200 * (6000 * ∑ j ∈ range 769, ∑ k ∈ range 769,
          a j * a k * gridWeight ((j : ℤ) - k)) ≤
        7 * 43200 * (∑ v ∈ range 888, H v ^ 2) +
        ∑ j ∈ range 769, max 0 (L - 7 * (∑ v ∈ Ico j (j + 120), H v) - Z j) ^ 2 := by
  let h j := ∑ v ∈ Ico j (j + 120), H v
  let R j := max 0 (L - 7 * h j - Z j)
  obtain ⟨a, ha⟩ := grid_solve78 (fun j => 7 * h j + R j)
  refine ⟨a, fun j hj => ?_, ?_⟩
  · rw [ha j hj]
    dsimp only [R]
    linarith only [le_max_right 0 (L - 7 * h j - Z j)]
  · have henergy : ∑ j ∈ range 769, a j * (7 * h j + R j) =
        6000 * ∑ j ∈ range 769, ∑ k ∈ range 769, a j * a k * gridWeight ((j : ℤ) - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [← ha j hj]
      simp only [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have hid := box_square_identity78 a H R
    have hw := sum_nonneg (s := range 888) fun v _ =>
      sq_nonneg ((∑ j ∈ range 769, boxEntry78 v j * a j) - H v)
    have hd := sum_nonneg (s := range 769) fun j _ => sq_nonneg (43200 * a j - R j)
    change _ ≤ _ + ∑ j ∈ range 769, R j ^ 2
    dsimp only [h] at henergy
    rw [henergy] at hid
    linarith only [hid, hw, hd]

/-- The decrease in the squared residual is increasing both in its original
size and in the amount of score available at the node. -/
theorem box_saving_mono78 {y x a b : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    y ^ 2 - max 0 (y - a) ^ 2 ≤ x ^ 2 - max 0 (x - b) ^ 2 := by
  calc y ^ 2 - max 0 (y - a) ^ 2 ≤ x ^ 2 - max 0 (x - a) ^ 2 := by
        rcases le_total x a with h | h
        · simp only [max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr (hyx.trans h))]
          gcongr
        · rw [max_eq_right (sub_nonneg.mpr h)]
          rcases le_total y a with h' | h'
          · rw [max_eq_left (sub_nonpos.mpr h')]
            have := pow_le_pow_left₀ hy h' 2
            nlinarith only [this, mul_nonneg ha (sub_nonneg.mpr h)]
          · rw [max_eq_right (sub_nonneg.mpr h')]
            nlinarith only [mul_nonneg ha (sub_nonneg.mpr hyx)]
    _ ≤ _ := by
      have h : max 0 (x - b) ≤ max 0 (x - a) := max_le_max_left 0 (sub_le_sub_left hab x)
      linarith only [pow_le_pow_left₀ (le_max_left 0 _) h 2]

/-- Saving at the common offsets of a centre interval gives a bound for the
whole grid. Nodes outside the image may simply be dropped from the saving. -/
theorem box_residual_le78 {ι : Type*} (offsets : Finset ι) (node : ι → ℕ)
    (hinj : Set.InjOn node ↑offsets) (hmem : ∀ t ∈ offsets, node t ∈ range 769)
    (X Z : ℕ → ℝ) (Y z : ι → ℝ) (hX : ∀ j ∈ range 769, 0 ≤ X j)
    (hZ : ∀ j ∈ range 769, 0 ≤ Z j)
    (hY : ∀ t ∈ offsets, 0 ≤ Y t ∧ Y t ≤ X (node t))
    (hz : ∀ t ∈ offsets, 0 ≤ z t ∧ z t ≤ Z (node t)) :
    (∑ j ∈ range 769, max 0 (X j - Z j) ^ 2) + (∑ t ∈ offsets, Y t ^ 2) ≤
      (∑ j ∈ range 769, X j ^ 2) + ∑ t ∈ offsets, max 0 (Y t - z t) ^ 2 := by
  classical
  let saving j := X j ^ 2 - max 0 (X j - Z j) ^ 2
  have h : ∑ t ∈ offsets, (Y t ^ 2 - max 0 (Y t - z t) ^ 2) ≤ ∑ j ∈ range 769, saving j := by
    calc _ ≤ ∑ t ∈ offsets, saving (node t) := sum_le_sum fun t ht =>
               box_saving_mono78 (hY t ht).1 (hY t ht).2 (hz t ht).1 (hz t ht).2
      _ = ∑ j ∈ offsets.image node, saving j := (sum_image hinj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · simpa only [image_subset_iff] using hmem
        · intro j hj _
          have hle : max 0 (X j - Z j) ≤ X j := max_le (hX j hj) (by linarith only [hZ j hj])
          exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left 0 _) hle 2)
  simp only [saving, sum_sub_distrib] at h
  linarith only [h]

end

end ErdosSwarm.Erdos530Gap78
