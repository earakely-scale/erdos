import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap93.SegmentRow
import ErdosSwarm.Erdos530Gap75.SeedLower

/-!
# G4′–G5′: the continuous lower bound (5) from the row certificates (Erdős #530, 93/100 plan)

`continuous_lower : AllRows → ContinuousLower` (slope2 Lemma 4, eq. (5) from (6)), with
`Plan.lean`'s statement. The helpers are in `ContinuousLowerProof`.

* G4a `broadForm_self_nonneg`: each broad tent of length `k` is the Gram matrix of the integer
  windows `[j, j + k)` (`tent_gram`), so `T = K − (287/1024) I` is positive semidefinite on
  `Nodes n`.
* G4b `row_lower`, (6): for masses `z ≥ 0` and any trial charges `c`,
  `zᵀKz + Σ L_j z_j ≥ 2 Σ z_j − rowCost n i s c`. Expand `(z − c)ᵀT(z − c) ≥ 0` and minimize
  each scalar square `(287/1024) z² − 2zb ≥ −(1024/287) b₊²` on `z ≥ 0`. `row_bound` rescales
  by `240` and reflects `j ↦ n − j` (`localRow_rev`) to reach every center from `AllRows`.
* G4c `phaseWeight_eq_localRow`: at phase `v` the outsider rounds to node `i = ⌊240y + v⌋` and
  a seed point to `j = ⌊240z + v⌋`, both in `[0, n]`. The image phase `v'` moves every node by
  the same integer under a translation, and reflects it under a reflection when `240y + v` and
  `240z + v` are not integers. So `phaseWeight` is `localRow n i s j` with
  `s = phaseCenter …`, the image node (reflected to `n − ·` for a reflection, where the depth is
  symmetric). `phase_lower` pushes the masses onto the nodes and applies `row_bound`.
* G4d `continuous_lower_of_rows`: by Gap75 `integral_floor_sub` and `W_interp`, the phase mean
  of `240 K(|⌊240z + v⌋ − ⌊240z' + v⌋|)` is `W(z − z')`. `phaseWeight` is measurable
  (Gap75 `measurable_of_three`) and bounded by `960` (`pay ≤ 240 K` from `SegmentRow`), so it is
  integrable. Its mean is `localWeight`. The phase inequality holds off the countable set
  where some point lands on the grid, and integrating it over `[0, 1]` gives (5).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory

namespace ContinuousLowerProof

noncomputable section

/- ## G4a. The broad tents are positive semidefinite on `Nodes n` -/

/-- A tent of length `m` is the Gram matrix of the integer windows `[j, j + m)`. -/
theorem tent_gram (n m : ℕ) (x : Nodes n → ℝ) :
    ∑ j : Nodes n, ∑ k : Nodes n, x j * x k * ((m - Nat.dist j.val k.val : ℕ) : ℝ) =
      ∑ r ∈ range (n + m),
        (∑ j : Nodes n, if j.val ≤ r ∧ r < j.val + m then x j else 0) ^ 2 := by
  symm
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hj := j.isLt
  have hk := k.isLt
  have hset : (range (n + m)).filter
      (fun r => (j.val ≤ r ∧ r < j.val + m) ∧ (k.val ≤ r ∧ r < k.val + m)) =
        Ico (max j.val k.val) (min j.val k.val + m) := by
    ext r
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have hcard : min j.val k.val + m - max j.val k.val = m - Nat.dist j.val k.val := by
    unfold Nat.dist
    omega
  calc ∑ r ∈ range (n + m),
        (if j.val ≤ r ∧ r < j.val + m then x j else 0) *
          (if k.val ≤ r ∧ r < k.val + m then x k else 0)
      = ∑ r ∈ range (n + m),
          if (j.val ≤ r ∧ r < j.val + m) ∧ (k.val ≤ r ∧ r < k.val + m) then x j * x k
          else 0 := by
        refine sum_congr rfl fun r _ => ?_
        by_cases h1 : j.val ≤ r ∧ r < j.val + m <;>
          by_cases h2 : k.val ≤ r ∧ r < k.val + m <;> simp [h1, h2]
    _ = _ := by
        rw [← sum_filter, sum_const, hset, Nat.card_Ico, nsmul_eq_mul, hcard]
        ring

theorem tent_form_nonneg (n m : ℕ) (x : Nodes n → ℝ) :
    0 ≤ ∑ j : Nodes n, ∑ k : Nodes n, x j * x k * ((m - Nat.dist j.val k.val : ℕ) : ℝ) := by
  rw [tent_gram]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The bilinear form of the broad part `T = K − (287/1024) I`. -/
def broadForm (n : ℕ) (x y : Nodes n → ℝ) : ℝ :=
  ∑ j : Nodes n, ∑ k : Nodes n, x j * y k * broad (Nat.dist j.val k.val)

theorem broad_eq_sum (r : ℕ) :
    broad r = (tents.map fun kw => (kw.2 : ℝ) / (1024 * (kw.1 : ℝ) ^ 2) *
      ((kw.1 - r : ℕ) : ℝ)).sum := by
  unfold broad
  congr 1
  refine List.map_congr_left fun kw _ => ?_
  push_cast
  ring

/-- **G4a.** `T` is positive semidefinite on the nodes `0, …, n`. -/
theorem broadForm_self_nonneg (n : ℕ) (x : Nodes n → ℝ) : 0 ≤ broadForm n x x := by
  have key : broadForm n x x = (tents.map fun kw => (kw.2 : ℝ) / (1024 * (kw.1 : ℝ) ^ 2) *
      ∑ j : Nodes n, ∑ k : Nodes n, x j * x k * ((kw.1 - Nat.dist j.val k.val : ℕ) : ℝ)).sum := by
    unfold broadForm
    simp only [broad_eq_sum, tents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mul_add, add_zero, sum_add_distrib, mul_sum]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_))) <;>
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [key]
  simp only [tents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := fun m => tent_form_nonneg n m x
  have h42 := this 42
  have h108 := this 108
  have h132 := this 132
  have h156 := this 156
  have h192 := this 192
  push_cast
  positivity

theorem broadForm_comm (n : ℕ) (x y : Nodes n → ℝ) : broadForm n x y = broadForm n y x := by
  unfold broadForm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [Nat.dist_comm]
  ring

/- ## G4b. The row inequality (6) -/

/-- The potential `(Tc)_j`, as in `rowCost`. -/
def broadPot (n : ℕ) (c : Nodes n → ℝ) (j : Nodes n) : ℝ :=
  ∑ k : Nodes n, broad (Nat.dist j.val k.val) * c k

theorem rowCost_eq (n i s : ℕ) (c : Nodes n → ℝ) :
    rowCost n i s c = broadForm n c c +
      1024 / 287 * ∑ j, (max 0 (1 - localRow n i s j / 2 - broadPot n c j)) ^ 2 := by
  unfold broadForm broadPot
  show (∑ j : Nodes n, c j * ∑ k : Nodes n, broad (Nat.dist j.val k.val) * c k) + _ = _
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- The scalar step: `a z² − 2 z b ≥ −b₊²/a` for `z ≥ 0`, at `a = 287/1024`. -/
theorem scalar_min {z b : ℝ} (hz : 0 ≤ z) :
    -(1024 / 287 * (max 0 b) ^ 2) ≤ 287 / 1024 * z ^ 2 - 2 * z * b := by
  have hb : b ≤ max 0 b := le_max_right _ _
  have h0 : 0 ≤ 2 * z * (max 0 b - b) := by
    have := sub_nonneg.mpr hb
    positivity
  nlinarith [sq_nonneg (287 / 1024 * z - max 0 b)]

/-- The integer kernel splits into its diagonal and broad parts. -/
theorem K_form (n : ℕ) (z : Nodes n → ℝ) :
    ∑ j : Nodes n, ∑ k : Nodes n, z j * z k * K (Nat.dist j.val k.val) =
      287 / 1024 * ∑ j, z j ^ 2 + broadForm n z z := by
  unfold K broadForm
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hd : ∀ k : Nodes n, Nat.dist j.val k.val = 0 ↔ k = j := by
    intro k
    exact ⟨fun h => (Fin.ext (Nat.eq_of_dist_eq_zero h)).symm,
      fun h => h ▸ Nat.dist_self _⟩
  simp only [mul_add, sum_add_distrib, hd, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  ring

/-- **G4b.** (6): for nonnegative masses `z` on the nodes and any trial charges `c`,
`zᵀKz + Σ_j L_j z_j ≥ 2 Σ_j z_j − rowCost`. -/
theorem row_lower (n i s : ℕ) (c z : Nodes n → ℝ) (hz : ∀ j, 0 ≤ z j) :
    2 * ∑ j, z j - rowCost n i s c ≤
      (∑ j : Nodes n, ∑ k : Nodes n, z j * z k * K (Nat.dist j.val k.val)) +
        ∑ j, localRow n i s j * z j := by
  have hpsd := broadForm_self_nonneg n (fun j => z j - c j)
  have hexp : broadForm n (fun j => z j - c j) (fun j => z j - c j) =
      broadForm n z z - 2 * broadForm n z c + broadForm n c c := by
    have hcz : broadForm n c z = broadForm n z c := broadForm_comm _ _ _
    have h4 : broadForm n (fun j => z j - c j) (fun j => z j - c j) =
        broadForm n z z - broadForm n z c - broadForm n c z + broadForm n c c := by
      unfold broadForm
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [h4, hcz]
    ring
  have hzc : broadForm n z c = ∑ j, z j * broadPot n c j := by
    unfold broadForm broadPot
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hpt : ∀ j, -(1024 / 287 * (max 0 (1 - localRow n i s j / 2 - broadPot n c j)) ^ 2) ≤
      287 / 1024 * z j ^ 2 - 2 * z j * (1 - localRow n i s j / 2 - broadPot n c j) :=
    fun j => scalar_min (hz j)
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Nodes n))) => hpt j
  rw [sum_neg_distrib, ← mul_sum] at hsum
  have hlin : ∑ j, (287 / 1024 * z j ^ 2 - 2 * z j * (1 - localRow n i s j / 2 -
      broadPot n c j)) = 287 / 1024 * ∑ j, z j ^ 2 - 2 * ∑ j, z j +
        ∑ j, localRow n i s j * z j + 2 * ∑ j, z j * broadPot n c j := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hlin] at hsum
  rw [rowCost_eq, K_form]
  rw [hexp, hzc] at hpsd
  linarith

/- ## Reflection and the rows from `AllRows` -/

/-- The endpoint distance is symmetric on `[0, n]`. -/
theorem depthAt_reflect {n : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ n) :
    depthAt n (n - x) = depthAt n x := by
  unfold depthAt
  omega

/-- Reflecting the nodes `j ↦ n − j` maps the row of `(i, s)` to the row of `(n − i, n − s)`. -/
theorem localRow_rev {n i s : ℕ} (hi : i ≤ n) (hs : s ≤ n) (j : Nodes n) :
    localRow n (n - i) (n - s) (Fin.rev j) = localRow n i s j := by
  have hj := j.isLt
  have hr : Nat.dist (Fin.rev j).val (n - i) = Nat.dist j.val i := by
    rw [Fin.val_rev]
    unfold Nat.dist
    omega
  have himg : ((n - s : ℕ) : ℤ) + ((Fin.rev j).val : ℤ) - ((n - i : ℕ) : ℤ) =
      (n : ℤ) - ((s : ℤ) + j.val - i) := by
    rw [Fin.val_rev]
    push_cast [Nat.sub_add_cancel (Nat.lt_succ_iff.mp hj), hi, hs]
    omega
  unfold localRow
  simp only []
  rw [hr, himg]
  have hmin : min (n - i) (n - (n - i)) = min i (n - i) := by omega
  rw [hmin]
  by_cases hin : 0 ≤ (s : ℤ) + j.val - i ∧ (s : ℤ) + j.val - i ≤ n
  · rw [if_pos (by omega), if_pos hin, depthAt_reflect hin.1 hin.2]
  · rw [if_neg (by omega), if_neg hin]

theorem dist_rev {n : ℕ} (j k : Nodes n) :
    Nat.dist (Fin.rev j).val (Fin.rev k).val = Nat.dist j.val k.val := by
  have := j.isLt
  have := k.isLt
  rw [Fin.val_rev, Fin.val_rev]
  unfold Nat.dist
  omega

/-- The rows of `AllRows`, rescaled to node masses `X` (`R = n/240`), at every center. -/
theorem row_bound (hr : AllRows) {n : ℕ} (hn : 288 ≤ n) (h8 : 8 ∣ n) {i s : ℕ} (hi : i ≤ n)
    (hs : s ≤ n) (X : Nodes n → ℝ) (hX : ∀ j, 0 ≤ X j) :
    2 * ∑ j, X j - n / 240 + beta ≤
      240 * (∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val)) +
        ∑ j, localRow n i s j * X j := by
  have key : ∀ i s : ℕ, 2 * i ≤ n → s ≤ n → ∀ X : Nodes n → ℝ, (∀ j, 0 ≤ X j) →
      2 * ∑ j, X j - n / 240 + beta ≤
        240 * (∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val)) +
          ∑ j, localRow n i s j * X j := by
    intro i s hi hs X hX
    obtain ⟨c, hc⟩ := hr n i s hn h8 hi hs
    have h := row_lower n i s c (fun j => 240 * X j) (fun j => by have := hX j; positivity)
    unfold RowOK at hc
    have e1 : ∑ j, (240 : ℝ) * X j = 240 * ∑ j, X j := by rw [mul_sum]
    have e2 : ∑ j : Nodes n, ∑ k : Nodes n, 240 * X j * (240 * X k) * K (Nat.dist j.val k.val) =
        240 * 240 * ∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val) := by
      simp only [mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    have e3 : ∑ j, localRow n i s j * (240 * X j) = 240 * ∑ j, localRow n i s j * X j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e1, e2, e3] at h
    linarith
  by_cases h2 : 2 * i ≤ n
  · exact key i s h2 hs X hX
  · have h := key (n - i) (n - s) (by omega) (Nat.sub_le _ _) (fun j => X (Fin.rev j))
      (fun j => hX _)
    have e1 : ∑ j : Nodes n, X (Fin.rev j) = ∑ j, X j := Equiv.sum_comp Fin.revPerm X
    have e2 : ∑ j : Nodes n, ∑ k : Nodes n, X (Fin.rev j) * X (Fin.rev k) *
        K (Nat.dist j.val k.val) = ∑ j : Nodes n, ∑ k : Nodes n, X j * X k *
          K (Nat.dist j.val k.val) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, dist_rev]
    have e3 : ∑ j : Nodes n, localRow n (n - i) (n - s) j * X (Fin.rev j) =
        ∑ j, localRow n i s j * X j := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, localRow_rev hi hs]
    rw [e1, e2, e3] at h
    exact h

/- ## The kernel between two rounded points -/

/-- `W` interpolates `240 K` linearly between the integer displacements. -/
theorem W_interp (d : ℝ) : W (d / 240) =
    (1 - Int.fract d) * (240 * K ⌊d⌋.natAbs) + Int.fract d * (240 * K (⌊d⌋ + 1).natAbs) := by
  unfold W
  have hr : |240 * (d / 240)| = |d| := by congr 1; ring
  simp only []
  rw [hr]
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    have e1 : (⌊d⌋₊ : ℤ) = ⌊d⌋ := Int.natCast_floor_eq_floor hd
    have e2 : ⌊d⌋.natAbs = ⌊d⌋₊ := by omega
    have e3 : (⌊d⌋ + 1).natAbs = ⌊d⌋₊ + 1 := by omega
    rw [e2, e3]
    ring
  · rw [abs_of_neg hd]
    have hnd : 0 ≤ -d := by linarith
    have e1 : (⌊-d⌋₊ : ℤ) = ⌊-d⌋ := Int.natCast_floor_eq_floor hnd
    by_cases hf : Int.fract d = 0
    · have hfl : (⌊d⌋ : ℝ) = d := by
        have := Int.floor_add_fract d
        rw [hf] at this
        linarith
      have hneg : ⌊-d⌋ = -⌊d⌋ := by
        have hd' : -d = ((-⌊d⌋ : ℤ) : ℝ) := by push_cast; linarith
        rw [hd', Int.floor_intCast]
      have hf' : Int.fract (-d) = 0 := by
        rw [Int.fract, hneg]
        push_cast
        linarith
      have e2 : ⌊d⌋.natAbs = ⌊-d⌋₊ := by omega
      rw [hf, hf', e2]
      ring
    · have hlt : (⌊d⌋ : ℝ) < d := by
        have := Int.floor_add_fract d
        have := Int.fract_nonneg d
        have : 0 < Int.fract d := lt_of_le_of_ne this (Ne.symm hf)
        linarith
      have hneg : ⌊-d⌋ = -⌊d⌋ - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [Int.lt_floor_add_one d]
      have hf' : Int.fract (-d) = 1 - Int.fract d := by
        rw [Int.fract, hneg, Int.fract]
        push_cast
        ring
      have e2 : ⌊d⌋.natAbs = ⌊-d⌋₊ + 1 := by omega
      have e3 : (⌊d⌋ + 1).natAbs = ⌊-d⌋₊ := by omega
      rw [hf', e2, e3]
      ring

/- ## G4c. The phase weight is a local row at the rounded nodes -/

theorem floor240_nat (n : ℕ) : ⌊240 * ((n : ℝ) / 240)⌋₊ = n := by
  rw [mul_div_cancel₀ _ (by norm_num : (240 : ℝ) ≠ 0)]
  exact Nat.floor_natCast n

/-- A point of `[0, n/240]` rounds into the nodes `[0, n]` at every phase `v ∈ [0, 1)`. -/
theorem node_mem {n : ℕ} {v z : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ (n : ℝ) / 240) : 0 ≤ node v z ∧ node v z ≤ n := by
  unfold node
  have h240 : 240 * z ≤ n := by
    have := mul_le_mul_of_nonneg_left hz1 (by norm_num : (0 : ℝ) ≤ 240)
    rwa [mul_div_cancel₀ _ (by norm_num : (240 : ℝ) ≠ 0)] at this
  constructor
  · exact Int.floor_nonneg.mpr (by linarith)
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith

/-- A translation moves every rounded node by the same integer. -/
theorem node_image_pos (c v w : ℝ) :
    node (imagePhase false c v) (Erdos530Gap103.isoR false c w) =
      node v w - ⌊v - 240 * c⌋ := by
  unfold node imagePhase Erdos530Gap103.isoR
  simp only [Bool.false_eq_true, if_false]
  rw [Int.fract]
  have e : 240 * (w + c) + (v - 240 * c - ⌊v - 240 * c⌋) =
      (240 * w + v) - ⌊v - 240 * c⌋ := by ring
  rw [e, Int.floor_sub_intCast]

/-- A reflection reflects the rounded node, off the phases where `240 w + v` is an integer. -/
theorem node_image_neg (c v w : ℝ) (hw : ((⌊240 * w + v⌋ : ℤ) : ℝ) ≠ 240 * w + v) :
    node (imagePhase true c v) (Erdos530Gap103.isoR true c w) =
      -node v w - 1 - ⌊-v - 240 * c⌋ := by
  unfold node imagePhase Erdos530Gap103.isoR
  simp only [if_true]
  rw [Int.fract]
  have e : 240 * (-w + c) + (-v - 240 * c - ⌊-v - 240 * c⌋) =
      -(240 * w + v) - ⌊-v - 240 * c⌋ := by ring
  rw [e, Int.floor_sub_intCast]
  have hlt := lt_of_le_of_ne (Int.floor_le (240 * w + v)) hw
  have hn : ⌊-(240 * w + v)⌋ = -⌊240 * w + v⌋ - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [Int.lt_floor_add_one (240 * w + v)]
  rw [hn]

/-- The image center of the row at phase `v`: the image node of the outsider, reflected
for a reflection. -/
def phaseCenter (n : ℕ) (neg : Bool) (c v y : ℝ) : ℕ :=
  if neg then n - (node (imagePhase neg c v) (Erdos530Gap103.isoR neg c y)).toNat
  else (node (imagePhase neg c v) (Erdos530Gap103.isoR neg c y)).toNat

theorem node_image_mem {n : ℕ} (neg : Bool) {c v y : ℝ}
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240)) :
    0 ≤ node (imagePhase neg c v) (Erdos530Gap103.isoR neg c y) ∧
      node (imagePhase neg c v) (Erdos530Gap103.isoR neg c y) ≤ n :=
  node_mem (Int.fract_nonneg _) (Int.fract_lt_one _) hgy.1 hgy.2

theorem phaseCenter_le (n : ℕ) (neg : Bool) {c v y : ℝ}
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240)) :
    phaseCenter n neg c v y ≤ n := by
  have h := node_image_mem (v := v) neg hgy
  unfold phaseCenter
  split_ifs <;> omega

/-- **G4c.** At a phase `v`, the incidence weight of a seed point rounded to node `j` is the
local row of the outsider's node `i` with image center `phaseCenter`. For a reflection the
phase must not put `240 y + v` or `240 z + v` on an integer. -/
theorem phaseWeight_eq_localRow {n : ℕ} {neg : Bool} {c v y z : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hy' : neg = true → ((⌊240 * y + v⌋ : ℤ) : ℝ) ≠ 240 * y + v)
    (hz' : neg = true → ((⌊240 * z + v⌋ : ℤ) : ℝ) ≠ 240 * z + v)
    (j : Nodes n) (hj : (j.val : ℤ) = node v z) :
    phaseWeight ((n : ℝ) / 240) neg c v y z =
      localRow n (node v y).toNat (phaseCenter n neg c v y) j := by
  obtain ⟨hi0, hin⟩ := node_mem hv0 hv1 hy.1 hy.2
  have hg := node_image_mem (v := v) neg hgy
  have hjn := j.isLt
  dsimp only [phaseWeight, localRow]
  rw [floor240_nat]
  have hr : (node v z - node v y).natAbs = Nat.dist j.val (node v y).toNat := by
    unfold Nat.dist
    omega
  have hd : depthAt n (node v y) = min (node v y).toNat (n - (node v y).toNat) := rfl
  rw [hr, hd]
  cases neg
  · have e1 := node_image_pos c v z
    have e2 := node_image_pos c v y
    simp only [phaseCenter, imagePhase, Bool.false_eq_true, if_false] at hg e1 e2 ⊢
    have himg : (((node (Int.fract (v - 240 * c)) (Erdos530Gap103.isoR false c y)).toNat : ℕ) : ℤ)
        + j.val - (node v y).toNat =
        node (Int.fract (v - 240 * c)) (Erdos530Gap103.isoR false c z) := by
      omega
    rw [himg]
  · have e1 := node_image_neg c v z (hz' rfl)
    have e2 := node_image_neg c v y (hy' rfl)
    simp only [phaseCenter, imagePhase, if_true] at hg e1 e2 ⊢
    set gj := node (Int.fract (-v - 240 * c)) (Erdos530Gap103.isoR true c z) with hgj
    have himg : (((n - (node (Int.fract (-v - 240 * c)) (Erdos530Gap103.isoR true c y)).toNat :
        ℕ) : ℤ) + j.val - (node v y).toNat) = n - gj := by
      omega
    rw [himg]
    by_cases h : 0 ≤ gj ∧ gj ≤ n
    · rw [if_pos h, if_pos (by omega), depthAt_reflect h.1 h.2]
    · rw [if_neg h, if_neg (by omega)]

/- ## The row inequality at one phase -/

/-- The node of a point at phase `v`, clamped into `Nodes n`. -/
def ndx (n : ℕ) (v z : ℝ) : Nodes n := ⟨min (node v z).toNat n, by omega⟩

theorem ndx_val {n : ℕ} {v z : ℝ} (h : 0 ≤ node v z ∧ node v z ≤ n) :
    ((ndx n v z).val : ℤ) = node v z := by
  unfold ndx
  simp only []
  omega

/-- Summing over the fibers of `f` the masses they carry. -/
theorem fiber_sum {n : ℕ} (S : Finset ℕ) (f : ℕ → Nodes n) (mass : ℕ → ℝ) (h : Nodes n → ℝ) :
    ∑ p, h p * (∑ j ∈ S, if f j = p then mass j else 0) = ∑ j ∈ S, mass j * h (f j) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp only [mem_univ, if_true]
  ring

/-- **G4c.** The row inequality at one phase `v`, for the rounded masses. -/
theorem phase_lower (hr : AllRows) {n : ℕ} (hn : 288 ≤ n) (h8 : 8 ∣ n) {neg : Bool}
    {c v y : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hy' : neg = true → ((⌊240 * y + v⌋ : ℤ) : ℝ) ≠ 240 * y + v)
    {S : Finset ℕ} {z mass : ℕ → ℝ} (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 ((n : ℝ) / 240))
    (hm : ∀ j ∈ S, 0 ≤ mass j)
    (hz' : ∀ j ∈ S, neg = true → ((⌊240 * z j + v⌋ : ℤ) : ℝ) ≠ 240 * z j + v) :
    2 * (∑ j ∈ S, mass j) - (n : ℝ) / 240 + beta ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
        ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) := by
  set f : ℕ → Nodes n := fun j => ndx n v (z j) with hf
  set X : Nodes n → ℝ := fun p => ∑ j ∈ S, if f j = p then mass j else 0 with hX
  have hX0 : ∀ p, 0 ≤ X p := fun p => sum_nonneg fun j hj => by
    split_ifs
    exacts [hm j hj, le_rfl]
  have hfv : ∀ j ∈ S, ((f j).val : ℤ) = node v (z j) := fun j hj =>
    ndx_val (node_mem hv0 hv1 (hz j hj).1 (hz j hj).2)
  obtain ⟨hi0, hin⟩ := node_mem hv0 hv1 hy.1 hy.2
  have h := row_bound hr hn h8 (i := (node v y).toNat) (s := phaseCenter n neg c v y)
    (by omega) (phaseCenter_le n neg hgy) X hX0
  have e1 : ∑ p, X p = ∑ j ∈ S, mass j := by
    have := fiber_sum S f mass (fun _ => 1)
    simpa using this
  have e2 : ∑ p : Nodes n, ∑ q : Nodes n, X p * X q * K (Nat.dist p.val q.val) =
      ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * K (node v (z j) - node v (z k)).natAbs := by
    have step1 : ∀ p : Nodes n, ∑ q : Nodes n, X p * X q * K (Nat.dist p.val q.val) =
        (∑ k ∈ S, mass k * K (Nat.dist p.val (f k).val)) * X p := by
      intro p
      rw [← fiber_sum S f mass (fun q => K (Nat.dist p.val q.val)), sum_mul]
      exact sum_congr rfl fun q _ => by ring
    simp_rw [step1]
    rw [fiber_sum S f mass (fun p => ∑ k ∈ S, mass k * K (Nat.dist p.val (f k).val))]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hjk : Nat.dist (f j).val (f k).val = (node v (z j) - node v (z k)).natAbs := by
      have := hfv j hj
      have := hfv k hk
      unfold Nat.dist
      omega
    rw [hjk]
    ring
  have e3 : ∑ p, localRow n (node v y).toNat (phaseCenter n neg c v y) p * X p =
      ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) := by
    rw [fiber_sum S f mass]
    refine sum_congr rfl fun j hj => ?_
    rw [phaseWeight_eq_localRow hv0 hv1 hy hgy hy' (hz' j hj) (f j) (hfv j hj)]
  have e4 : ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs) =
      240 * ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * K (node v (z j) - node v (z k)).natAbs := by
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [e1, e2, e3] at h
  rw [e4]
  exact h

/- ## G4d. Averaging over the phase -/

theorem pay_nonneg (r t : ℕ) : 0 ≤ pay r t := by
  unfold pay
  positivity

theorem pay_le (r t : ℕ) : pay r t ≤ 240 * K r := by
  unfold pay
  have h1 : (payNum r t : ℝ) ≤ SegmentRow.height r := by exact_mod_cast SegmentRow.payNum_le_height r t
  have h2 := SegmentRow.height_le r
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)]
  linarith

theorem broad_le_one (r : ℕ) : broad r ≤ 1 := by
  simp only [broad, tents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  calc _ ≤ ((54 * 42 : ℕ) : ℝ) / (1024 * ((42 : ℕ) : ℝ) ^ 2) +
        (((99 * 108 : ℕ) : ℝ) / (1024 * ((108 : ℕ) : ℝ) ^ 2) +
        (((89 * 132 : ℕ) : ℝ) / (1024 * ((132 : ℕ) : ℝ) ^ 2) +
        (((332 * 156 : ℕ) : ℝ) / (1024 * ((156 : ℕ) : ℝ) ^ 2) +
        (((163 * 192 : ℕ) : ℝ) / (1024 * ((192 : ℕ) : ℝ) ^ 2) + 0)))) := by
        gcongr <;> exact Nat.sub_le _ _
    _ ≤ 1 := by norm_num

theorem K_le_two (r : ℕ) : K r ≤ 2 := by
  unfold K
  have := broad_le_one r
  split_ifs <;> linarith

/-- The incidence weight is bounded, uniformly in the phase. -/
theorem abs_phaseWeight_le (R : ℝ) (neg : Bool) (c v y z : ℝ) :
    |phaseWeight R neg c v y z| ≤ 960 := by
  dsimp only [phaseWeight]
  split_ifs
  · set r := (node v z - node v y).natAbs
    have h0 := SegmentRow.K_nonneg r
    have h1 := K_le_two r
    have := pay_nonneg r (depthAt ⌊240 * R⌋₊ (node v y))
    have := pay_le r (depthAt ⌊240 * R⌋₊ (node v y))
    have := pay_nonneg r (depthAt ⌊240 * R⌋₊
      (node (imagePhase neg c v) (Erdos530Gap103.isoR neg c z)))
    have := pay_le r (depthAt ⌊240 * R⌋₊
      (node (imagePhase neg c v) (Erdos530Gap103.isoR neg c z)))
    rw [abs_le]
    constructor <;> linarith
  · have h0 := SegmentRow.K_nonneg (node v z - node v y).natAbs
    have h1 := K_le_two (node v z - node v y).natAbs
    rw [abs_le]
    constructor <;> linarith

/-- The incidence weight is a measurable function of the phase. -/
theorem measurable_phaseWeight (R : ℝ) (neg : Bool) (c y z : ℝ) :
    Measurable fun v => phaseWeight R neg c v y z := by
  have m1 : ∀ w : ℝ, Measurable fun v : ℝ => 240 * w + v := fun w => by fun_prop
  have hin : Measurable fun v : ℝ => 240 * Erdos530Gap103.isoR neg c z +
      Int.fract ((if neg then -v else v) - 240 * c) := by
    refine measurable_const.add (Measurable.fract ?_)
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  exact Erdos530Gap75.measurable_of_three
    (fun a b g => if 0 ≤ g ∧ g ≤ (⌊240 * R⌋₊ : ℤ) then
      240 * K (b - a).natAbs + pay (b - a).natAbs (depthAt ⌊240 * R⌋₊ a) -
        pay (b - a).natAbs (depthAt ⌊240 * R⌋₊ g)
      else 2 * 240 * K (b - a).natAbs)
    (Measurable.floor (m1 y)) (Measurable.floor (m1 z)) (Measurable.floor hin)

theorem intervalIntegrable_phaseWeight (R : ℝ) (neg : Bool) (c y z a b : ℝ) :
    IntervalIntegrable (fun v => phaseWeight R neg c v y z) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 960) measure_Ioc_lt_top.ne
    (measurable_phaseWeight R neg c y z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs]
  exact abs_phaseWeight_le R neg c v y z

/-- The mean over the phase of `240 K` between two rounded points is `W`. -/
theorem integral_kernel_floor (x x' : ℝ) :
    IntervalIntegrable (fun v => 240 * K (node v x - node v x').natAbs) volume 0 1 ∧
    ∫ v in (0 : ℝ)..1, 240 * K (node v x - node v x').natAbs = W (x - x') := by
  obtain ⟨h1, h2⟩ := Erdos530Gap75.integral_floor_sub (fun d : ℤ => 240 * K d.natAbs)
    (240 * x) (240 * x')
  refine ⟨h1, ?_⟩
  rw [show (∫ v in (0 : ℝ)..1, 240 * K (node v x - node v x').natAbs) = _ from h2]
  have hw := W_interp (240 * x - 240 * x')
  rw [show (240 * x - 240 * x') / 240 = x - x' by ring] at hw
  rw [hw]

/-- **G4′–G5′.** The row certificates give the continuous lower bound (5). -/
theorem continuous_lower_of_rows (hr : AllRows) : ContinuousLower := by
  intro n hn h8
  dsimp only
  intro y hy neg c hgy S z mass hz hm
  have hE : ∀ j k, IntervalIntegrable
      (fun v => mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) volume 0 1 :=
    fun j k => (integral_kernel_floor (z j) (z k)).1.const_mul _
  have hP : ∀ j, IntervalIntegrable
      (fun v => mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) volume 0 1 :=
    fun j => (intervalIntegrable_phaseWeight _ neg c y (z j) 0 1).const_mul _
  have hE1 : ∀ j, IntervalIntegrable (fun v => ∑ k ∈ S,
      mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) volume 0 1 :=
    fun j => Erdos530Gap75.intervalIntegrable_sum' S fun k _ => hE j k
  have hEi : IntervalIntegrable (fun v => ∑ j ∈ S, ∑ k ∈ S,
      mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) volume 0 1 :=
    Erdos530Gap75.intervalIntegrable_sum' S fun j _ => hE1 j
  have hPi : IntervalIntegrable (fun v => ∑ j ∈ S,
      mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) volume 0 1 :=
    Erdos530Gap75.intervalIntegrable_sum' S fun j _ => hP j
  have hint : ∫ v in (0 : ℝ)..1, ((∑ j ∈ S, ∑ k ∈ S,
      mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
        ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) =
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * localWeight ((n : ℝ) / 240) neg c y (z j) := by
    rw [intervalIntegral.integral_add hEi hPi]
    congr 1
    · rw [intervalIntegral.integral_finsetSum (f := fun j v => ∑ k ∈ S,
        mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) fun j _ => hE1 j]
      refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (f := fun k v =>
        mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) fun k _ => hE j k]
      refine sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, (integral_kernel_floor (z j) (z k)).2]
    · rw [intervalIntegral.integral_finsetSum (f := fun j v =>
        mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) fun j _ => hP j]
      refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      rfl
  -- the phases where a point lands on the grid
  set B : Set ℝ := {1} ∪ ⋃ k : ℤ, ({(k : ℝ) - 240 * y} ∪ ⋃ j ∈ S, {(k : ℝ) - 240 * z j})
    with hBdef
  have hB : B.Countable :=
    (Set.countable_singleton _).union (Set.countable_iUnion fun k =>
      (Set.countable_singleton _).union (S.countable_toSet.biUnion fun j _ =>
        Set.countable_singleton _))
  have hnot : ∀ᵐ v ∂(volume : Measure ℝ), v ∉ B :=
    measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero volume)
  have hae : (fun _ : ℝ => 2 * (∑ j ∈ S, mass j) - (n : ℝ) / 240 + beta) ≤ᵐ[volume.restrict
      (Set.Icc (0 : ℝ) 1)] fun v => (∑ j ∈ S, ∑ k ∈ S,
        mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
          ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnot] with v hv hvB
    have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun e => hvB (Or.inl e)
    refine phase_lower hr hn h8 hv.1 hv1 hy hgy (fun _ heq => hvB (Or.inr ?_)) hz hm
      (fun j hj _ heq => hvB (Or.inr ?_))
    · exact Set.mem_iUnion.mpr ⟨⌊240 * y + v⌋, Or.inl (Set.mem_singleton_iff.mpr (by linarith))⟩
    · exact Set.mem_iUnion.mpr ⟨⌊240 * z j + v⌋, Or.inr (Set.mem_biUnion hj
        (Set.mem_singleton_iff.mpr (by linarith)))⟩
  have hmono := intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
    (hEi.add hPi) hae
  rw [hint, intervalIntegral.integral_const] at hmono
  simpa using hmono

end

end ContinuousLowerProof

/-- **G4′–G5′** (slope2 Lemma 4). The row certificates (6) give the continuous lower bound (5)
for every nonnegative atomic measure on `[0, R]`, `R = n/240`. -/
theorem continuous_lower (_hr : AllRows) : ContinuousLower :=
  ContinuousLowerProof.continuous_lower_of_rows _hr

end ErdosSwarm.Erdos530Gap93
