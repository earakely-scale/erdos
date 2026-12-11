import ErdosSwarm.Erdos530Gap93.Width
import ErdosSwarm.Erdos530Gap93.StretchRows
import ErdosSwarm.Erdos530Gap75.SeedLower
import ErdosSwarm.Erdos530Gap96.Energy

/-!
# E1′: the transfer budget of the 93/100 row of Erdős #530 (slope2 Lemma 3)

This proves `transfer_budget : TransferBudget` (Plan.lean, `Data.lean`), the energy upper bound
(4) of `experiments/erdos530/upper-slope2/NOTES.md` at the grid radii `R = n/240`. It ports
Gap75 `Charging` (paired phases) and Gap94 `Transfer` (rectangle sum).

* E1a. The kernel `W` is the mixture `(287 T_{1/240} + 54 T_{42/240} + 99 T_{108/240} +
  89 T_{132/240} + 332 T_{156/240} + 163 T_{192/240}) / 1024` of Gap96 tents
  (`W_eq_tents`). Hence it is even, nonnegative and at most `W 0`, and its right-rectangle sum
  is at most `1/(2ε)`. The phase average of `2 · 240 K` of a rounded displacement is `2 W`
  (`integral_kernel`, from Gap75 `integral_floor_sub`).
* E1b. Every phase weight lies in `[0, 2 · 240 K_r]`, so `localWeight ≤ 2 W(z - y)`.
* E1c. Two matched incidences at one distance use maps of the same orientation
  (`partner_neg`). At the image phase `v' = {±v - 240c}` the partner's nodes are the images, so
  its two transfer terms are those of the incidence, exchanged, and both images are host nodes
  in `[0, n]` (`pair_phase`, off the countably many phases where a point is a node). Averaging
  over `v` gives `2 W(z - y)` for the pair (`pair_local`). No measurability of the phase weight
  is needed: if one average is not measurable it is zero, and the other is at most `2 W`.
* E1d. As in Gap94 `transfer_budget`: unpaired incidences cost at most `2 W 0` each, a matched
  distance is absent from the seed, and the seed costs `W 0 (|S| + 2V)` with
  `V = ∑ (r_S(d) - 1)₊` beyond one kernel weight per distance (`seed_budget`). Multiplying by
  `R²/M` gives (4).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory
open ErdosSwarm.Erdos530Gap103 (isoR)
open ErdosSwarm.Erdos530Gap93.SegmentRow (K_nonneg)
open ErdosSwarm.Erdos530Gap93.WidthProof (pay_le_K phaseWeight_nonneg)

namespace TransferBudgetProof

/- ## E1a: the kernel as a mixture of tents -/

/-- Linear interpolation of `(k - r)₊` between consecutive integers. -/
theorem interp_tent (k n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * ((k - n : ℕ) : ℝ) + t * ((k - (n + 1) : ℕ) : ℝ) =
      max 0 ((k : ℝ) - (n + t)) := by
  rcases le_or_gt (n + 1) k with h | h
  · have h' : ((n : ℝ) + 1) ≤ k := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_sub h, max_eq_right (by linarith)]
    push_cast
    ring
  · have h' : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega),
      max_eq_left (by linarith)]
    simp

/-- Gap96's tent of half-width `k/240`. -/
theorem tent_scaled {k : ℕ} (hk : 0 < k) (z : ℝ) :
    Erdos530Gap96.tent ((k : ℝ) / 240) z = 240 / (k : ℝ) ^ 2 * max 0 ((k : ℝ) - |240 * z|) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Erdos530Gap96.tent
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 240)]
  have e : 1 - |z| / ((k : ℝ) / 240) = ((k : ℝ) - 240 * |z|) / k := by field_simp
  rw [e]
  rcases le_total ((k : ℝ) - 240 * |z|) 0 with h | h
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hk'.le), max_eq_left h]
    simp
  · rw [max_eq_right (div_nonneg h hk'.le), max_eq_right h]
    field_simp

private theorem K_expand (r : ℕ) :
    K r = 287 / 1024 * ((1 - r : ℕ) : ℝ) + 54 / (1024 * 42 ^ 2) * ((42 - r : ℕ) : ℝ) +
      99 / (1024 * 108 ^ 2) * ((108 - r : ℕ) : ℝ) + 89 / (1024 * 132 ^ 2) * ((132 - r : ℕ) : ℝ) +
      332 / (1024 * 156 ^ 2) * ((156 - r : ℕ) : ℝ) +
      163 / (1024 * 192 ^ 2) * ((192 - r : ℕ) : ℝ) := by
  rw [K, Stretch.broad_eq]
  simp only [Stretch.tent, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hr : r = 0
  · subst hr
    simp only [if_true, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  · rw [if_neg hr, Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.mpr hr)]
    simp only [Nat.cast_zero]
    ring

/-- `W` is a mixture of six Gap96 tents with weights `287, 54, 99, 89, 332, 163` over `1024`. -/
theorem W_eq_tents (z : ℝ) :
    W z = 287 / 1024 * Erdos530Gap96.tent (1 / 240) z +
      54 / 1024 * Erdos530Gap96.tent (42 / 240) z + 99 / 1024 * Erdos530Gap96.tent (108 / 240) z +
      89 / 1024 * Erdos530Gap96.tent (132 / 240) z +
      332 / 1024 * Erdos530Gap96.tent (156 / 240) z +
      163 / 1024 * Erdos530Gap96.tent (192 / 240) z := by
  have e1 := tent_scaled (k := 1) (by norm_num) z
  have e2 := tent_scaled (k := 42) (by norm_num) z
  have e3 := tent_scaled (k := 108) (by norm_num) z
  have e4 := tent_scaled (k := 132) (by norm_num) z
  have e5 := tent_scaled (k := 156) (by norm_num) z
  have e6 := tent_scaled (k := 192) (by norm_num) z
  simp only [Nat.cast_one, Nat.cast_ofNat] at e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, e6]
  have hx0 : 0 ≤ |240 * z| := abs_nonneg _
  have hnt : ((⌊|240 * z|⌋₊ : ℕ) : ℝ) + Int.fract |240 * z| = |240 * z| := by
    rw [natCast_floor_eq_intCast_floor hx0]
    exact Int.floor_add_fract _
  have ht0 := Int.fract_nonneg |240 * z|
  have ht1 := Int.fract_lt_one |240 * z|
  have i1 := interp_tent 1 ⌊|240 * z|⌋₊ ht0 ht1
  have i2 := interp_tent 42 ⌊|240 * z|⌋₊ ht0 ht1
  have i3 := interp_tent 108 ⌊|240 * z|⌋₊ ht0 ht1
  have i4 := interp_tent 132 ⌊|240 * z|⌋₊ ht0 ht1
  have i5 := interp_tent 156 ⌊|240 * z|⌋₊ ht0 ht1
  have i6 := interp_tent 192 ⌊|240 * z|⌋₊ ht0 ht1
  simp only [Nat.cast_one, Nat.cast_ofNat, hnt] at i1 i2 i3 i4 i5 i6
  show 240 * ((1 - Int.fract |240 * z|) * K ⌊|240 * z|⌋₊ +
    Int.fract |240 * z| * K (⌊|240 * z|⌋₊ + 1)) = _
  rw [K_expand, K_expand]
  linear_combination (240 * 287 / 1024 : ℝ) * i1 + (240 * 54 / (1024 * 42 ^ 2) : ℝ) * i2 +
    (240 * 99 / (1024 * 108 ^ 2) : ℝ) * i3 + (240 * 89 / (1024 * 132 ^ 2) : ℝ) * i4 +
    (240 * 332 / (1024 * 156 ^ 2) : ℝ) * i5 + (240 * 163 / (1024 * 192 ^ 2) : ℝ) * i6

theorem W_even (z : ℝ) : W (-z) = W z := by
  simp only [W, mul_neg, abs_neg]

theorem W_nonneg (z : ℝ) : 0 ≤ W z := by
  rw [W_eq_tents]
  have := Erdos530Gap96.W96_tent_nonneg (h := 1 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_nonneg (h := 42 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_nonneg (h := 108 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_nonneg (h := 132 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_nonneg (h := 156 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_nonneg (h := 192 / 240) (by norm_num) z
  positivity

theorem W_le_peak (z : ℝ) : W z ≤ W 0 := by
  rw [W_eq_tents, W_eq_tents 0]
  have := Erdos530Gap96.W96_tent_le (h := 1 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_le (h := 42 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_le (h := 108 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_le (h := 132 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_le (h := 156 / 240) (by norm_num) z
  have := Erdos530Gap96.W96_tent_le (h := 192 / 240) (by norm_num) z
  linarith

/-- Right rectangles: the tent weights sum to one. -/
theorem W_sum_le {ε : ℝ} (hε : 0 < ε) (M : ℕ) : ∑ d ∈ Icc 1 M, W (ε * d) ≤ 1 / (2 * ε) := by
  simp only [W_eq_tents, sum_add_distrib, ← mul_sum]
  have := Erdos530Gap96.tent_sum_le_96 (h := 1 / 240) (by norm_num) hε M
  have := Erdos530Gap96.tent_sum_le_96 (h := 42 / 240) (by norm_num) hε M
  have := Erdos530Gap96.tent_sum_le_96 (h := 108 / 240) (by norm_num) hε M
  have := Erdos530Gap96.tent_sum_le_96 (h := 132 / 240) (by norm_num) hε M
  have := Erdos530Gap96.tent_sum_le_96 (h := 156 / 240) (by norm_num) hε M
  have := Erdos530Gap96.tent_sum_le_96 (h := 192 / 240) (by norm_num) hε M
  linarith

private theorem interp_nonneg (Φ : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (1 - Int.fract d) * Φ ⌊d⌋.natAbs + Int.fract d * Φ (⌊d⌋ + 1).natAbs =
      (1 - Int.fract |d|) * Φ ⌊|d|⌋₊ + Int.fract |d| * Φ (⌊|d|⌋₊ + 1) := by
  rw [abs_of_nonneg hd]
  have h0 : 0 ≤ ⌊d⌋ := Int.floor_nonneg.mpr hd
  have e : ⌊d⌋.toNat = ⌊d⌋₊ := Int.floor_toNat d
  have e1 : ⌊d⌋.natAbs = ⌊d⌋₊ := by omega
  have e2 : (⌊d⌋ + 1).natAbs = ⌊d⌋₊ + 1 := by omega
  rw [e1, e2]

/-- The phase average of `2 · 240 K` at a rounded displacement is `2 W`. -/
theorem integral_kernel (y z : ℝ) :
    IntervalIntegrable (fun v : ℝ => 480 * K (node v z - node v y).natAbs) volume 0 1 ∧
      ∫ v in (0 : ℝ)..1, 480 * K (node v z - node v y).natAbs = 2 * W (z - y) := by
  have key (y z : ℝ) (hyz : y ≤ z) :
      IntervalIntegrable (fun v : ℝ => 480 * K (node v z - node v y).natAbs) volume 0 1 ∧
        ∫ v in (0 : ℝ)..1, 480 * K (node v z - node v y).natAbs = 2 * W (z - y) := by
    obtain ⟨hi, he⟩ :=
      Erdos530Gap75.integral_floor_sub (fun k : ℤ => 480 * K k.natAbs) (240 * z) (240 * y)
    refine ⟨hi, ?_⟩
    simp only [node]
    rw [he, interp_nonneg (fun r => 480 * K r) (by linarith), ← mul_sub]
    simp only [W]
    ring
  rcases le_total y z with h | h
  · exact key y z h
  · have hc (v : ℝ) : (node v z - node v y).natAbs = (node v y - node v z).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    simp only [hc]
    rw [show z - y = -(y - z) by ring, W_even]
    exact key z y h

/- ## E1b: one incidence -/

theorem phaseWeight_le (R : ℝ) (neg : Bool) (c v y z : ℝ) :
    phaseWeight R neg c v y z ≤ 480 * K (node v z - node v y).natAbs := by
  unfold phaseWeight
  dsimp only
  have hK := K_nonneg (node v z - node v y).natAbs
  have hp := pay_le_K (node v z - node v y).natAbs (depthAt ⌊240 * R⌋₊ (node v y))
  have hp0 : 0 ≤ pay (node v z - node v y).natAbs
      (depthAt ⌊240 * R⌋₊ (node (imagePhase neg c v) (isoR neg c z))) := by
    unfold pay; positivity
  split_ifs <;> linarith

theorem localWeight_le (R : ℝ) (neg : Bool) (c y z : ℝ) :
    localWeight R neg c y z ≤ 2 * W (z - y) := by
  unfold localWeight
  rw [← (integral_kernel y z).2, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun v => phaseWeight_nonneg R neg c v y z)
    (integral_kernel y z).1.1 (Filter.Eventually.of_forall fun v => phaseWeight_le R neg c v y z)

/- ## E1c: the paired phases -/

/-- The image phase preserves the uniform measure on `[0,1)`. -/
theorem integral_comp_imagePhase (neg : Bool) (c : ℝ) (h : ℝ → ℝ) :
    ∫ v in (0 : ℝ)..1, h (imagePhase neg c v) = ∫ w in (0 : ℝ)..1, h w := by
  have hH : Function.Periodic (fun u => h (Int.fract u)) 1 := fun u => by
    simp only [Int.fract_add_one]
  have h01 : ∫ u in (0 : ℝ)..1, h (Int.fract u) = ∫ w in (0 : ℝ)..1, h w := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu => by
      simp only [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  rw [← h01]
  cases neg
  · have hs := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1)
      (fun u => h (Int.fract u)) (240 * c)
    simp only [imagePhase, Bool.false_eq_true, if_false]
    rw [hs, show (1 : ℝ) - 240 * c = 0 - 240 * c + 1 by ring,
      hH.intervalIntegral_add_eq (0 - 240 * c) 0, zero_add]
  · simp only [imagePhase, if_true]
    have hn := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun u => h (Int.fract (u - 240 * c)))
    have hs := intervalIntegral.integral_comp_sub_right (a := -1) (b := -0)
      (fun u => h (Int.fract u)) (240 * c)
    rw [hn, hs, show -(0 : ℝ) - 240 * c = -1 - 240 * c + 1 by ring,
      hH.intervalIntegral_add_eq (-1 - 240 * c) 0, zero_add]

/-- A translation shifts every rounded node by the same integer. -/
theorem node_image_pos (c v u : ℝ) :
    node (imagePhase false c v) (isoR false c u) = node v u - ⌊v - 240 * c⌋ := by
  simp only [node, imagePhase, isoR, Bool.false_eq_true, if_false, Int.fract]
  rw [← Int.floor_sub_intCast]
  congr 1
  ring

/-- A reflection sends `⌊a⌋` to `-⌈a⌉` up to the same integer. -/
theorem node_image_neg (c v u : ℝ) :
    node (imagePhase true c v) (isoR true c u) = -⌈240 * u + v⌉ - ⌊-v - 240 * c⌋ := by
  simp only [node, imagePhase, isoR, if_true, Int.fract]
  rw [← Int.floor_neg, ← Int.floor_sub_intCast]
  congr 1
  ring

private theorem ceil_eq_floor_add_one {a : ℝ} (ha : ∀ k : ℤ, (k : ℝ) ≠ a) : ⌈a⌉ = ⌊a⌋ + 1 := by
  rw [Int.ceil_eq_iff]
  push_cast
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 : (⌊a⌋ : ℝ) ≠ a := ha _
  constructor
  · linarith [lt_of_le_of_ne h1 h3]
  · linarith

/-- The isometry preserves rounded displacements, off the phases where a point is a node. -/
theorem natAbs_node_image (neg : Bool) (c v u₁ u₂ : ℝ)
    (h₁ : ∀ k : ℤ, (k : ℝ) ≠ 240 * u₁ + v) (h₂ : ∀ k : ℤ, (k : ℝ) ≠ 240 * u₂ + v) :
    (node (imagePhase neg c v) (isoR neg c u₁) - node (imagePhase neg c v) (isoR neg c u₂)).natAbs =
      (node v u₁ - node v u₂).natAbs := by
  cases neg
  · rw [node_image_pos, node_image_pos]
    congr 1
    ring
  · rw [node_image_neg, node_image_neg, ceil_eq_floor_add_one h₁, ceil_eq_floor_add_one h₂]
    simp only [node]
    omega

/-- The image phase of the inverse map undoes the image phase. -/
theorem imagePhase_inv {neg : Bool} {c c' v y : ℝ} (hc : isoR neg c' (isoR neg c y) = y)
    (hv0 : 0 ≤ v) (hv1 : v < 1) : imagePhase neg c' (imagePhase neg c v) = v := by
  cases neg
  · simp only [isoR, Bool.false_eq_true, if_false] at hc
    have e : c' = -c := by linarith
    simp only [imagePhase, Bool.false_eq_true, if_false, Int.fract, e]
    rw [show v - 240 * c - (⌊v - 240 * c⌋ : ℝ) - 240 * -c = v - (⌊v - 240 * c⌋ : ℝ) by ring,
      Int.floor_sub_intCast, Int.floor_eq_zero_iff.mpr ⟨hv0, hv1⟩]
    simp
  · simp only [isoR, if_true] at hc
    have e : c' = c := by linarith
    simp only [imagePhase, if_true, Int.fract, e]
    rw [show -(-v - 240 * c - (⌊-v - 240 * c⌋ : ℝ)) - 240 * c = v + (⌊-v - 240 * c⌋ : ℝ) by ring,
      Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨hv0, hv1⟩]
    simp

/-- Points of `[0, R]`, `R = n/240`, round into `[0, n]`. -/
theorem node_mem {n : ℕ} {v u : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (hu : u ∈ Set.Icc 0 ((n : ℝ) / 240)) :
    0 ≤ node v u ∧ node v u ≤ n := by
  unfold node
  constructor
  · exact Int.floor_nonneg.mpr (by linarith [hu.1])
  · have : 240 * u + v < (n : ℝ) + 1 := by linarith [hu.2]
    have h := Int.floor_le (240 * u + v)
    have : ((⌊240 * u + v⌋ : ℤ) : ℝ) < (n : ℝ) + 1 := lt_of_le_of_lt h this
    exact_mod_cast (show ⌊240 * u + v⌋ < (n : ℤ) + 1 by exact_mod_cast this) |> Int.lt_add_one_iff.mp

/-- E1c. At the paired phase, the partner's two transfer terms are the incidence's, exchanged,
and its displacement has the same length. Both outsiders are host points, so both weights are
of the form (3), and they sum to `2 · 240 K_r`. -/
theorem pair_phase {n : ℕ} {neg : Bool} {c c' v y z ys zs : ℝ}
    (hys : isoR neg c z = ys) (hzs : isoR neg c y = zs) (hinv : isoR neg c' zs = y)
    (hy : y ∈ Set.Icc 0 ((n : ℝ) / 240)) (hys' : ys ∈ Set.Icc 0 ((n : ℝ) / 240))
    (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hyv : ∀ k : ℤ, (k : ℝ) ≠ 240 * y + v) (hzv : ∀ k : ℤ, (k : ℝ) ≠ 240 * z + v) :
    phaseWeight ((n : ℝ) / 240) neg c v y z +
        phaseWeight ((n : ℝ) / 240) neg c' (imagePhase neg c v) ys zs =
      480 * K (node v z - node v y).natAbs := by
  have hn : ⌊240 * ((n : ℝ) / 240)⌋₊ = n := by
    rw [show 240 * ((n : ℝ) / 240) = n by ring, Nat.floor_natCast]
  have hw0 := Int.fract_nonneg ((if neg then -v else v) - 240 * c)
  have hw1 := Int.fract_lt_one ((if neg then -v else v) - 240 * c)
  have hinv' : isoR neg c' (isoR neg c y) = y := by rw [hzs]; exact hinv
  have hback := imagePhase_inv hinv' hv0 hv1
  have hr := natAbs_node_image neg c v z y hzv hyv
  rw [hys, hzs] at hr
  have hi := node_mem hv0 hv1 hy
  have hgj := node_mem (n := n) hw0 hw1 hys'
  unfold phaseWeight
  dsimp only
  rw [hn, hback, hinv, hys]
  change _ + (if 0 ≤ node v y ∧ node v y ≤ (n : ℤ) then _ else _) = _
  rw [if_pos (show 0 ≤ node (imagePhase neg c v) ys ∧ node (imagePhase neg c v) ys ≤ (n : ℤ)
    from hgj), if_pos hi]
  rw [show (node (imagePhase neg c v) zs - node (imagePhase neg c v) ys).natAbs =
    (node v z - node v y).natAbs by rw [← hr, ← Int.natAbs_neg, neg_sub]]
  ring

/-- A point is a node only on countably many phases. -/
theorem ae_not_node (y : ℝ) : ∀ᵐ v ∂(volume : Measure ℝ), ∀ k : ℤ, (k : ℝ) ≠ 240 * y + v := by
  have h0 := (Set.countable_range fun k : ℤ => (k : ℝ) - 240 * y).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun v hv => ?_) h0
  change ¬ ∀ k : ℤ, (k : ℝ) ≠ 240 * y + v at hv
  obtain ⟨k, hk⟩ := not_forall.mp hv
  replace hk := not_not.mp hk
  exact ⟨k, by simp only; linarith⟩

/-- E1c integrated. A matched pair of incidences spends at most `2 W(z - y)`. If both phase
weights are measurable this is the phase average of `pair_phase`; otherwise one of the two
averages is zero and the other is at most the phase average of `2 · 240 K`. -/
theorem pair_local {n : ℕ} {neg : Bool} {c c' y z ys zs : ℝ}
    (hys : isoR neg c z = ys) (hzs : isoR neg c y = zs) (hinv : isoR neg c' zs = y)
    (hy : y ∈ Set.Icc 0 ((n : ℝ) / 240)) (hys' : ys ∈ Set.Icc 0 ((n : ℝ) / 240)) :
    localWeight ((n : ℝ) / 240) neg c y z + localWeight ((n : ℝ) / 240) neg c' ys zs ≤
      2 * W (z - y) := by
  have hG := integral_comp_imagePhase neg c (fun w => phaseWeight ((n : ℝ) / 240) neg c' w ys zs)
  obtain ⟨hki, hke⟩ := integral_kernel y z
  unfold localWeight
  rw [← hG, ← hke, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  set μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  set F := fun v => phaseWeight ((n : ℝ) / 240) neg c v y z
  set G := fun v => phaseWeight ((n : ℝ) / 240) neg c' (imagePhase neg c v) ys zs
  set k := fun v : ℝ => 480 * K (node v z - node v y).natAbs
  have hk : Integrable k μ := hki.1
  have hsum : ∀ᵐ v ∂μ, F v + G v = k v := by
    have h1 := ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) 1) (ae_not_node y)
    have h2 := ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) 1) (ae_not_node z)
    have h3 : ∀ᵐ v ∂μ, v ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have h4 : ∀ᵐ v ∂μ, v ≠ 1 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))
    filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
    exact pair_phase hys hzs hinv hy hys' hv3.1.le (lt_of_le_of_ne hv3.2 hv4) hv1 hv2
  have hF0 (v : ℝ) : 0 ≤ F v := phaseWeight_nonneg _ neg c v y z
  have hG0 (v : ℝ) : 0 ≤ G v := phaseWeight_nonneg _ neg c' _ ys zs
  have hFk : ∀ᵐ v ∂μ, F v ≤ k v := hsum.mono fun v hv => by linarith [hG0 v]
  have hGk : ∀ᵐ v ∂μ, G v ≤ k v := hsum.mono fun v hv => by linarith [hF0 v]
  by_cases hFm : AEStronglyMeasurable F μ
  · by_cases hGm : AEStronglyMeasurable G μ
    · have hFi : Integrable F μ := hk.mono' hFm
        (hFk.mono fun v hv => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 v)]; exact hv)
      have hGi : Integrable G μ := hk.mono' hGm
        (hGk.mono fun v hv => by rw [Real.norm_eq_abs, abs_of_nonneg (hG0 v)]; exact hv)
      rw [← integral_add hFi hGi]
      exact le_of_eq (integral_congr_ae hsum)
    · rw [integral_non_aestronglyMeasurable hGm, add_zero]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hk hFk
  · rw [integral_non_aestronglyMeasurable hFm, zero_add]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall hG0) hk hGk

/- ## E1d: the rectangle sum -/

open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94 (point Matched)
open ErdosSwarm.Erdos530Gap103 (iso)
open ErdosSwarm.Erdos530Gap96 (diffCount)

/-- `point` turns the integer isometry `t` into the real isometry with shift `mapShift`. -/
theorem point_iso (M : ℕ) (R : ℝ) (t : Bool × ℤ) (a : ℤ) :
    point M R (iso t a) = isoR t.1 (mapShift M R t) (point M R a) := by
  obtain ⟨b, s⟩ := t
  cases b <;>
    simp only [point, iso, isoR, mapShift, if_true, Bool.false_eq_true, if_false] <;>
    push_cast <;> ring

/-- Host points lie in `[0, R]`. -/
theorem point_mem {M : ℕ} {R : ℝ} (hR : 0 ≤ R) {a : ℕ} (ha : a ∈ host M) :
    point M R a ∈ Set.Icc 0 R := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp ha
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) ≤ M := by exact_mod_cast h2
  simp only [point, Int.cast_natCast]
  constructor
  · exact div_nonneg (mul_nonneg hR (by linarith)) hM.le
  · rw [div_le_iff₀ hM]
    nlinarith

/-- An even kernel on the rescaled host depends only on the natural-number distance. -/
theorem kernel_point (Φ : ℝ → ℝ) (heven : ∀ z, Φ (-z) = Φ z) (M : ℕ) (R : ℝ)
    (a b : ℕ) : Φ (point M R a - point M R b) = Φ (R / M * Nat.dist a b) := by
  simp only [point, Int.cast_natCast]
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    congr 1
    ring
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← heven]
    congr 1
    ring

abbrev gap (p : ℕ × ℕ) : ℕ := Nat.dist p.1 p.2

theorem natAbs_sub_eq_dist (a b : ℕ) : ((a : ℤ) - b).natAbs = Nat.dist a b := by
  unfold Nat.dist
  omega

/-- The averaged weight `L_{y,g}(z)` of the incidence `p = (outsider, seed point)`. -/
noncomputable def incScore (M : ℕ) (R : ℝ) (g : ℕ → Bool × ℤ) (p : ℕ × ℕ) : ℝ :=
  localWeight R (g p.1).1 (mapShift M R (g p.1)) (point M R p.1) (point M R p.2)

theorem incScore_le (M : ℕ) (R : ℝ) (g : ℕ → Bool × ℤ) (p : ℕ × ℕ) :
    incScore M R g p ≤ 2 * W (R / M * gap p) := by
  have h := localWeight_le R (g p.1).1 (mapShift M R (g p.1)) (point M R p.1) (point M R p.2)
  rwa [kernel_point W W_even, Nat.dist_comm] at h

/-- Two matched incidences at one distance use mirrored maps of the same orientation. -/
theorem partner_neg {p q : ℕ × ℕ} {t t' : Bool × ℤ} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (h1 : (q.1 : ℤ) = iso t p.2) (h2 : (q.2 : ℤ) = iso t p.1)
    (h3 : (p.1 : ℤ) = iso t' q.2) (h4 : (p.2 : ℤ) = iso t' q.1) : t'.1 = t.1 := by
  have hp' : (p.1 : ℤ) ≠ p.2 := by exact_mod_cast hp
  have hq' : (q.1 : ℤ) ≠ q.2 := by exact_mod_cast hq
  obtain ⟨b, s⟩ := t
  obtain ⟨b', s'⟩ := t'
  cases b <;> cases b' <;> simp only [iso, if_true, Bool.false_eq_true, if_false] at h1 h2 h3 h4 ⊢
    <;> omega

/-- At a fixed distance there is at most one partner for any incidence, and a pair spends at
most two kernel weights (`pair_local`). -/
theorem fiber_score_le {M n : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hB : B ⊆ host M) (hdisj : Disjoint B S) (hm : Matched S B A g) (d : ℕ) :
    ∑ p ∈ A.filter (fun p => gap p = d), incScore M ((n : ℝ) / 240) g p ≤
      2 * W ((n : ℝ) / 240 / M * d) := by
  classical
  set R := (n : ℝ) / 240 with hRdef
  have hR : 0 ≤ R := by positivity
  let F := A.filter fun p => gap p = d
  change ∑ p ∈ F, _ ≤ _
  have partner {p q : ℕ × ℕ} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) :
      (q.1 : ℤ) = iso (g p.1) p.2 ∧ (q.2 : ℤ) = iso (g p.1) p.1 := by
    obtain ⟨hpA, hpd⟩ := mem_filter.mp hp
    obtain ⟨hqA, hqd⟩ := mem_filter.mp hq
    apply hm.2.2 p hpA q hqA hne
    simpa only [natAbs_sub_eq_dist] using hpd.trans hqd.symm
  have hne_of {p : ℕ × ℕ} (hp : p ∈ F) : p.1 ≠ p.2 := by
    obtain ⟨h1, h2⟩ := mem_product.mp (hm.1 (mem_filter.mp hp).1)
    exact fun e => disjoint_left.mp hdisj h1 (e ▸ h2)
  have hpt {p : ℕ × ℕ} (hp : p ∈ F) : point M R p.1 ∈ Set.Icc 0 R :=
    point_mem hR (hB (mem_product.mp (hm.1 (mem_filter.mp hp).1)).1)
  have hcard : F.card ≤ 2 := by
    by_contra! h
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp h
    have eqQ := partner hp hq hpq
    have eqR := partner hp hr hpr
    exact hqr (Prod.ext (by exact_mod_cast eqQ.1.trans eqR.1.symm)
      (by exact_mod_cast eqQ.2.trans eqR.2.symm))
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h | h | h
  · rw [card_eq_zero.mp h, sum_empty]
    exact mul_nonneg (by norm_num) (W_nonneg _)
  · obtain ⟨p, hF⟩ := card_eq_one.mp h
    have hp : p ∈ F := by simp [hF]
    rw [hF, sum_singleton, ← (mem_filter.mp hp).2]
    exact incScore_le M R g p
  · obtain ⟨p, q, hpq, hF⟩ := card_eq_two.mp h
    have hp : p ∈ F := by simp [hF]
    have hq : q ∈ F := by simp [hF]
    obtain ⟨h1, h2⟩ := partner hp hq hpq
    obtain ⟨h3, h4⟩ := partner hq hp hpq.symm
    have hneg := partner_neg (hne_of hp) (hne_of hq) h1 h2 h3 h4
    rw [hF, sum_pair hpq, ← (mem_filter.mp hp).2]
    have hpair := pair_local (n := n) (neg := (g p.1).1) (c := mapShift M R (g p.1))
      (c' := mapShift M R (g q.1)) (y := point M R p.1) (z := point M R p.2)
      (ys := point M R q.1) (zs := point M R q.2)
      (by rw [← point_iso, ← h1]) (by rw [← point_iso, ← h2])
      (by rw [← hneg, ← point_iso, ← h3]) (hpt hp) (hpt hq)
    rw [kernel_point W W_even, Nat.dist_comm] at hpair
    unfold incScore
    rw [hneg]
    exact hpair

/-- The seed spends at most one kernel weight per distance plus the peak per repeat, and avoids
the distances of `D`, which therefore can take two more weights each. -/
theorem seed_budget {M : ℕ} {S D : Finset ℕ} (hS : S ⊆ host M) (hD : D ⊆ Icc 1 M)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, Nat.dist a b ∉ D)
    (φ : ℕ → ℝ) (hpos : ∀ d, 0 ≤ φ d) (hpeak : ∀ d, φ d ≤ φ 0) :
    (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + 2 * ∑ d ∈ D, φ d ≤
      2 * ∑ d ∈ Icc 1 M, φ d + φ 0 * (2 * excess M S + S.card) := by
  classical
  set T := Icc 1 M
  have hhost : ∀ {a}, a ∈ host M → 1 ≤ a ∧ a ≤ M := fun ha => mem_Icc.mp ha
  have hseed : ∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b) ≤
      S.card * φ 0 + ∑ d ∈ T, 2 * (diffCount S d : ℝ) * φ d := by
    rw [← sum_product' S S (fun a b => φ (Nat.dist a b)),
      ← sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : ℕ × ℕ => p.1 = p.2)]
    refine add_le_add ?_ ?_
    · calc
        _ = ∑ p ∈ (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2), φ 0 :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, Nat.dist_self]
        _ = ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2)).card * φ 0 := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ S.card * φ 0 := by
          gcongr
          · exact hpos 0
          refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
          · intro p hp
            exact (mem_product.mp (mem_filter.mp hp).1).1
          · intro p hp q hq hpq
            have hp2 := (mem_filter.mp hp).2
            have hq2 := (mem_filter.mp hq).2
            exact Prod.ext hpq (by rw [← hp2, ← hq2]; exact hpq)
    · have hmaps : ∀ p ∈ (S ×ˢ S).filter (fun p : ℕ × ℕ => ¬ p.1 = p.2),
          Nat.dist p.1 p.2 ∈ T := by
        intro p hp
        obtain ⟨hp, hne⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have := hhost (hS h1)
        have := hhost (hS h2)
        simp only [T, mem_Icc, Nat.dist]
        omega
      rw [← sum_fiberwise_of_maps_to' hmaps φ]
      refine sum_le_sum fun d _ => ?_
      rw [sum_const, nsmul_eq_mul]
      gcongr
      · exact hpos d
      · have h := Erdos530Gap96.card_dist_le S d
        have hsub : (((S ×ˢ S).filter fun p : ℕ × ℕ => ¬ p.1 = p.2).filter
            fun p => Nat.dist p.1 p.2 = d) ⊆ (S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d := by
          intro p hp
          simp only [mem_filter] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
        have := (card_le_card hsub).trans h
        exact_mod_cast this
  have hDsum : ∑ d ∈ D, φ d = ∑ d ∈ T, if d ∈ D then φ d else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr hD]
  have hterm : ∀ d ∈ T, 2 * (diffCount S d : ℝ) * φ d + 2 * (if d ∈ D then φ d else 0) ≤
      2 * φ d + 2 * φ 0 * ((diffCount S d - 1 : ℕ) : ℝ) := by
    intro d _
    have hφd := hpos d
    have hφ := hpeak d
    by_cases hd : d ∈ D
    · have h0 : diffCount S d = 0 := by
        rw [diffCount, card_eq_zero, filter_eq_empty_iff]
        intro p hp he
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hdist : Nat.dist p.1 p.2 = d := by
          rw [he]; unfold Nat.dist; omega
        exact havoid p.1 h1 p.2 h2 (hdist ▸ hd)
      rw [h0, if_pos hd]
      simp
    · rw [if_neg hd]
      rcases Nat.eq_zero_or_pos (diffCount S d) with h0 | h0
      · rw [h0]; simp; linarith
      · have hr : (1 : ℝ) ≤ diffCount S d := by exact_mod_cast h0
        rw [Nat.cast_sub h0]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hφ (sub_nonneg.mpr hr)]
  have hsumT := sum_le_sum hterm
  simp only [sum_add_distrib] at hsumT
  have hex : excess M S = ∑ d ∈ T, ((diffCount S d - 1 : ℕ) : ℝ) := rfl
  have e1 : ∑ d ∈ T, 2 * (if d ∈ D then φ d else 0) = 2 * ∑ d ∈ D, φ d := by
    rw [hDsum, mul_sum]
  have e2 : ∑ d ∈ T, 2 * φ d = 2 * ∑ d ∈ T, φ d := by rw [mul_sum]
  have e3 : ∑ d ∈ T, 2 * φ 0 * ((diffCount S d - 1 : ℕ) : ℝ) = 2 * φ 0 * excess M S := by
    rw [hex, mul_sum]
  linarith [hseed, hsumT, e1, e2, e3]

end TransferBudgetProof

open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94 (point Matched)
open TransferBudgetProof in
/-- E1′. slope2 Lemma 3 at the grid radii `R = n/240`. -/
theorem transfer_budget : TransferBudget := by
  classical
  intro M n S B A g hM hn _h8
  dsimp only
  intro hS hB hdisj hm
  set R := (n : ℝ) / 240 with hRdef
  have hR : 0 < R := by
    have : (288 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hRdef]; positivity
  let D := A.image gap
  let φ (d : ℕ) := W (R / M * d)
  have hφ0 : φ 0 = W 0 := by simp [φ]
  have hpeak d : φ d ≤ φ 0 := by rw [hφ0]; exact W_le_peak _
  have hD : D ⊆ Icc 1 M := by
    rintro d hd
    obtain ⟨⟨x, a⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hx, ha⟩ := mem_product.mp (hm.1 hp)
    have hne : x ≠ a := fun e => disjoint_left.mp hdisj (e ▸ hx) ha
    have hxM := (mem_Icc.mp (hB hx)).2
    have haM := (mem_Icc.mp (hS ha)).2
    exact mem_Icc.mpr ⟨Nat.dist_pos_of_ne hne, by dsimp [gap, Nat.dist]; omega⟩
  have havoid (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) : Nat.dist a b ∉ D := by
    rintro hd
    obtain ⟨p, hp, he⟩ := mem_image.mp hd
    apply hm.2.1 p hp a ha b hb
    simpa only [natAbs_sub_eq_dist] using he.symm
  have hs := seed_budget hS hD havoid φ (fun _ => W_nonneg _) hpeak
  have hgood : ∑ p ∈ A, incScore M R g p ≤ 2 * ∑ d ∈ D, φ d := by
    rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem gap hp) (incScore M R g),
      mul_sum]
    exact sum_le_sum fun d _ => fiber_score_le hB hdisj hm d
  have hbad : ∑ p ∈ (B ×ˢ S) \ A, incScore M R g p ≤
      ((B ×ˢ S) \ A).card * (2 * φ 0) := by
    calc
      _ ≤ ∑ _p ∈ (B ×ˢ S) \ A, 2 * φ 0 :=
        sum_le_sum fun p _ => (incScore_le M R g p).trans
          (mul_le_mul_of_nonneg_left (hpeak (gap p)) (by norm_num))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hgrid : 2 * ∑ d ∈ Icc 1 M, φ d ≤ (M : ℝ) / R := calc
    _ ≤ 2 * (1 / (2 * (R / M))) :=
      mul_le_mul_of_nonneg_left (W_sum_le (div_pos hR hMr) M) (by norm_num)
    _ = _ := by field_simp
  have hraw : (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + ∑ p ∈ B ×ˢ S, incScore M R g p ≤
      M / R + W 0 * (S.card + 2 * excess M S + 2 * (((B ×ˢ S) \ A).card : ℝ)) := by
    rw [← sum_sdiff hm.1]
    rw [hφ0] at hs hbad
    linarith only [hs, hgood, hbad, hgrid]
  have hsq : (R / m M) ^ 2 = R ^ 2 / M := by rw [div_pow, Real.sq_sqrt hMr.le]
  have hlhs : budgetLHS M R S B g =
      (R / m M) ^ 2 * ((∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + ∑ p ∈ B ×ˢ S, incScore M R g p) := by
    simp only [budgetLHS, kernel_point W W_even, sum_product, incScore, φ]
  rw [hlhs]
  calc _ ≤ (R / m M) ^ 2 * (M / R + W 0 * (S.card + 2 * excess M S +
        2 * (((B ×ˢ S) \ A).card : ℝ))) := mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
    _ = _ := by
      rw [hsq]
      field_simp

end ErdosSwarm.Erdos530Gap93
