import ErdosSwarm.Erdos530Gap103.Assembly
import ErdosSwarm.Erdos530Gap75.SeedLower
import ErdosSwarm.Erdos530Gap75.Share

/-!
# The charging lemma for the coupled shifts (74/75 plan, brief A1b)

`charging : Charging P`, the statement of `Plan.lean`, for every allocation table `P`
(§1 property 1, §2 (4) and the last paragraph of §2 of
`experiments/erdos530/upper-smaller-k3/NOTES.md`).

A distance that `S` misses occurs in at most two retained incidences `(x, a)`, `(x', a')`,
and then `x' = T a`, `a' = T x` for the integer isometry `T = iso (g x)`, while
`g x' = isoInv (g x)` (`eq_isoInv_of_fix`: the composite fixes the two points `a ≠ x`).

* One incidence costs at most `W(y − t)`: the share is at most `1` and the rounded weight
  has mean `W(y − t)` over the shift (`score_le_kernel`).
* Two incidences cost exactly `W(y − t)` together (`score_add_score`). For a shift
  `v ∈ (0, 1)` of the first, use the shift `v' = {σv − 16r}` for the second. Then the rounded
  nodes of the second incidence are the images of those of the first under
  `G = gridIso neg r v`, its integer isometry is `isoInv G`, the two grid weights agree and
  the two shares add to one by `share_add_share` (`roundedScore_add_partner`; for a
  reflection the two shifts where `16t + v` or `16y + v` is an integer are excluded). The
  map `v ↦ {σv − 16r}` preserves the measure of `(0, 1)`, so the second rounded score still
  averages to its `score`.

The sum over the retained incidences is then at most the missing weight, as in
`Erdos530Gap78.second_occurrence`.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (coord iso isoInv isoR coord_iso coord_mem_Ioo)

noncomputable section

/- ## One incidence -/

theorem gridWeight_neg (n : ℤ) : gridWeight (-n) = gridWeight n := by
  unfold gridWeight
  rw [Int.cast_neg, neg_div, kernel_neg]

theorem kernel_le_zero (y : ℝ) : kernel y ≤ kernel 0 := by
  rw [kernel_zero]
  exact kernel_le y

/-- One incidence costs at most the kernel weight of its distance. -/
theorem score_le_kernel (P : Allocation) (t y : ℝ) (neg : Bool) (r : ℝ) :
    score P t y neg r ≤ kernel (y - t) := by
  obtain ⟨hint, hval⟩ := integral_gridWeight_floor y t
  rw [← hval]
  unfold score
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_roundedScore P t y neg r 0 1) hint fun v _ => ?_
  unfold roundedScore nodeScore
  calc gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) *
        share P (gridIso neg r v) ⌊16 * t + v⌋ ⌊16 * y + v⌋
      ≤ gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) * 1 :=
        mul_le_mul_of_nonneg_left (share_mem P _ _ _).2 (gridWeight_nonneg _)
    _ = _ := mul_one _

/- ## The paired incidence at the coupled shift -/

/-- A rounded host point is a node of `[0, 512]`. -/
theorem floor_node_mem {t v : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 32) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    ⌊16 * t + v⌋ ∈ Icc (0 : ℤ) 512 := by
  rw [mem_Icc]
  constructor
  · exact Int.floor_nonneg.mpr (by linarith [ht.1, hv.1])
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [ht.2, hv.2]

/-- For `v ∈ (0, 1)` the sum `x + v` is an integer only at the shift `v = 1 − {x}`. -/
theorem floor_add_ne {x v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hne : v ≠ 1 - Int.fract x) :
    ((⌊x + v⌋ : ℤ) : ℝ) ≠ x + v := by
  intro h
  apply hne
  have : Int.fract x = 1 - v :=
    Int.fract_eq_iff.mpr ⟨by linarith [hv.2], by linarith [hv.1], ⌊x + v⌋ - 1, by
      push_cast; linarith⟩
  linarith

/-- **The coupled shifts** (§2 (4)). At a shift `v` of the incidence `(t, y)` and the shift
`{σv − 16r}` of the transported incidence `(g(y), g(t))` with the inverse isometry, the two
rounded scores add up to the rounded weight. -/
theorem roundedScore_add_partner (P : Allocation) {t y r v : ℝ} (neg : Bool)
    (ht : t ∈ Set.Icc (0 : ℝ) 32) (hy : y ∈ Set.Icc (0 : ℝ) 32)
    (ht' : isoR neg r y ∈ Set.Icc (0 : ℝ) 32) (hy' : isoR neg r t ∈ Set.Icc (0 : ℝ) 32)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hvt : neg = true → ((⌊16 * t + v⌋ : ℤ) : ℝ) ≠ 16 * t + v)
    (hvy : neg = true → ((⌊16 * y + v⌋ : ℤ) : ℝ) ≠ 16 * y + v) :
    roundedScore P t y neg r v +
      roundedScore P (isoR neg r y) (isoR neg r t) neg (if neg then r else -r)
        (Int.fract ((if neg then -v else v) - 16 * r)) =
      gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) := by
  have hv0 : ⌊v⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hv.1.le, hv.2⟩
  have hi := floor_node_mem ht ⟨hv.1.le, hv.2⟩
  have hj := floor_node_mem hy ⟨hv.1.le, hv.2⟩
  cases neg
  · -- translation
    simp only [Bool.false_eq_true, if_false, isoR] at ht' hy' ⊢
    have hu : Int.fract (v - 16 * r) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have m1 := floor_node_mem ht' hu
    have m2 := floor_node_mem hy' hu
    have e1 : ⌊16 * (y + r) + Int.fract (v - 16 * r)⌋ = ⌊16 * y + v⌋ + -⌊v - 16 * r⌋ := by
      rw [← Int.floor_add_intCast]
      congr 1
      rw [Int.fract]
      push_cast
      ring
    have e2 : ⌊16 * (t + r) + Int.fract (v - 16 * r)⌋ = ⌊16 * t + v⌋ + -⌊v - 16 * r⌋ := by
      rw [← Int.floor_add_intCast]
      congr 1
      rw [Int.fract]
      push_cast
      ring
    have e3 : ⌊Int.fract (v - 16 * r) - 16 * -r⌋ = -⌊v - 16 * r⌋ := by
      have : Int.fract (v - 16 * r) - 16 * -r = v + ((-⌊v - 16 * r⌋ : ℤ) : ℝ) := by
        rw [Int.fract]
        push_cast
        ring
      rw [this, Int.floor_add_intCast, hv0, zero_add]
    rw [e1] at m1
    rw [e2] at m2
    have hs := share_add_share P (false, -⌊v - 16 * r⌋) hi hj
      (by simpa only [iso, Bool.false_eq_true, if_false] using m2)
      (by simpa only [iso, Bool.false_eq_true, if_false] using m1)
    simp only [iso, isoInv, Bool.false_eq_true, if_false] at hs
    simp only [roundedScore, gridIso, nodeScore, Bool.false_eq_true, if_false, sub_zero, e1, e2,
      e3]
    have hw : gridWeight (⌊16 * t + v⌋ + -⌊v - 16 * r⌋ - (⌊16 * y + v⌋ + -⌊v - 16 * r⌋)) =
        gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) := by
      rw [← gridWeight_neg]
      congr 1
      ring
    rw [hw]
    linear_combination gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) * hs
  · -- reflection
    simp only [if_true, isoR] at ht' hy' ⊢
    have hu : Int.fract (-v - 16 * r) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have m1 := floor_node_mem ht' hu
    have m2 := floor_node_mem hy' hu
    have key : ∀ x : ℝ, ((⌊16 * x + v⌋ : ℤ) : ℝ) ≠ 16 * x + v →
        ⌊16 * (-x + r) + Int.fract (-v - 16 * r)⌋ =
          -⌊16 * x + v⌋ + (-⌊-v - 16 * r⌋ - 1) := by
      intro x hx
      have hlt : ((⌊16 * x + v⌋ : ℤ) : ℝ) < 16 * x + v := lt_of_le_of_ne (Int.floor_le _) hx
      rw [Int.floor_eq_iff, Int.fract]
      push_cast
      constructor
      · linarith [Int.lt_floor_add_one (16 * x + v)]
      · linarith
    have e1 := key y (hvy rfl)
    have e2 := key t (hvt rfl)
    have e3 : ⌊-Int.fract (-v - 16 * r) - 16 * r⌋ = ⌊-v - 16 * r⌋ := by
      have : -Int.fract (-v - 16 * r) - 16 * r = v + ((⌊-v - 16 * r⌋ : ℤ) : ℝ) := by
        rw [Int.fract]
        ring
      rw [this, Int.floor_add_intCast, hv0, zero_add]
    rw [e1] at m1
    rw [e2] at m2
    have hs := share_add_share P (true, -⌊-v - 16 * r⌋ - 1) hi hj
      (by simpa only [iso, if_true] using m2) (by simpa only [iso, if_true] using m1)
    simp only [iso, isoInv, if_true] at hs
    simp only [roundedScore, gridIso, nodeScore, if_true, e1, e2, e3]
    have hw : gridWeight (-⌊16 * t + v⌋ + (-⌊-v - 16 * r⌋ - 1) -
        (-⌊16 * y + v⌋ + (-⌊-v - 16 * r⌋ - 1))) =
        gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) := by
      congr 1
      ring
    rw [hw]
    linear_combination gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) * hs

/-- **Property 1 of §1 for a repeated distance.** The scores of an incidence `(t, y)` under
`g` and of the transported incidence `(g(y), g(t))` under `g⁻¹` add up to `W(y − t)`. -/
theorem score_add_score (P : Allocation) {t y r : ℝ} (neg : Bool)
    (ht : t ∈ Set.Icc (0 : ℝ) 32) (hy : y ∈ Set.Icc (0 : ℝ) 32)
    (ht' : isoR neg r y ∈ Set.Icc (0 : ℝ) 32) (hy' : isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    score P t y neg r +
      score P (isoR neg r y) (isoR neg r t) neg (if neg then r else -r) = kernel (y - t) := by
  -- the second rounded score, extended periodically in the shift
  set F : ℝ → ℝ := fun u =>
    roundedScore P (isoR neg r y) (isoR neg r t) neg (if neg then r else -r) (Int.fract u)
    with hF
  have hper : Function.Periodic F 1 := fun u => by
    simp only [hF, Int.fract_add_one]
  have hA : score P (isoR neg r y) (isoR neg r t) neg (if neg then r else -r) =
      ∫ u in (0 : ℝ)..1, F u := by
    unfold score
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [hF]
    rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  have hC : ∫ v in (0 : ℝ)..1, F ((if neg then -v else v) - 16 * r) =
      ∫ u in (0 : ℝ)..1, F u := by
    cases neg
    · simp only [Bool.false_eq_true, if_false]
      rw [intervalIntegral.integral_comp_sub_right (fun u => F u) (16 * r)]
      have h := hper.intervalIntegral_add_eq (0 - 16 * r) 0
      rw [show (1 : ℝ) - 16 * r = 0 - 16 * r + 1 by ring, h, zero_add]
    · simp only [if_true]
      have e : (fun v : ℝ => F (-v - 16 * r)) = fun v => F (-(16 * r) - v) :=
        funext fun v => by congr 1; ring
      rw [e, intervalIntegral.integral_comp_sub_left (fun u => F u) (-(16 * r))]
      have h := hper.intervalIntegral_add_eq (-(16 * r) - 1) 0
      rw [show -(16 * r) - 0 = -(16 * r) - 1 + 1 by ring, h, zero_add]
  have hB : ∫ v in (0 : ℝ)..1, F ((if neg then -v else v) - 16 * r) =
      ∫ v in (0 : ℝ)..1,
        (gridWeight (⌊16 * y + v⌋ - ⌊16 * t + v⌋) - roundedScore P t y neg r v) := by
    apply intervalIntegral.integral_congr_ae
    have hfin : ({1, 1 - Int.fract (16 * t), 1 - Int.fract (16 * y)} : Set ℝ).Countable :=
      (Set.toFinite _).countable
    filter_upwards [hfin.ae_notMem volume] with v hv hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hv.1⟩
    rw [eq_sub_iff_add_eq']
    exact roundedScore_add_partner P neg ht hy ht' hy' hv'
      (fun _ => floor_add_ne hv' hv.2.1) (fun _ => floor_add_ne hv' hv.2.2)
  obtain ⟨hint, hval⟩ := integral_gridWeight_floor y t
  rw [hA, ← hC, hB,
    intervalIntegral.integral_sub hint (intervalIntegrable_roundedScore P t y neg r 0 1), hval]
  unfold score
  ring

/- ## The retained incidences -/

/-- An integer isometry whose composite with `g` fixes two points is the inverse of `g`. -/
theorem eq_isoInv_of_fix {g g' : Bool × ℤ} {a x : ℤ} (hne : a ≠ x)
    (ha : iso g' (iso g a) = a) (hx : iso g' (iso g x) = x) : g' = isoInv g := by
  rcases g with ⟨b, c⟩
  rcases g' with ⟨b', c'⟩
  cases b <;> cases b' <;> simp only [iso, isoInv, Bool.false_eq_true, if_false, if_true,
    Prod.mk.injEq, true_and, Bool.true_eq_false, false_and] at ha hx ⊢ <;> omega

theorem isoShift_isoInv (M : ℕ) (g : Bool × ℤ) :
    isoShift M (isoInv g) = if g.1 then isoShift M g else -isoShift M g := by
  rcases g with ⟨b, c⟩
  cases b <;> simp [isoShift, isoInv]
  ring

private theorem kernel_abs (y : ℝ) : kernel |y| = kernel y := by
  rcases abs_cases y with h | h <;> rw [h.1]
  exact kernel_neg y

private theorem kernel_coord_sub (M a x : ℕ) :
    kernel (coord M a - coord M x) = kernel (32 * (((x : ℤ) - a).natAbs : ℝ) / M) := by
  have e : coord M a - coord M x = 32 * ((a : ℝ) - x) / M := by
    unfold coord
    push_cast
    ring
  have habs : (((x : ℤ) - a).natAbs : ℝ) = |(a : ℝ) - x| := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_sub_comm]
    push_cast
    rfl
  have h : 32 * |(a : ℝ) - x| / M = |32 * ((a : ℝ) - x) / M| := by
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  rw [e, habs, h, kernel_abs]

/-- **Brief A1b.** The charging lemma: grouping the retained incidences by distance costs at
most the missing weight; each discarded incidence costs at most `kernel 0`. -/
theorem charging (P : Allocation) : Charging P := by
  intro M S B Pr g hS hB hP hD hg
  classical
  let len (p : ℕ × ℕ) := ((p.1 : ℤ) - p.2).natAbs
  let W (d : ℕ) := kernel (32 * (d : ℝ) / M)
  let cost (p : ℕ × ℕ) :=
    score P (coord M p.1) (coord M p.2) (g p.1).1 (isoShift M (g p.1))
  have hker (p : ℕ × ℕ) : kernel (coord M p.2 - coord M p.1) = W (len p) :=
    kernel_coord_sub M p.2 p.1
  have hone (p : ℕ × ℕ) : cost p ≤ W (len p) := (score_le_kernel _ _ _ _ _).trans_eq (hker p)
  have hcoord1 {p : ℕ × ℕ} (hp : p ∈ Pr) : coord M p.1 ∈ Set.Icc (0 : ℝ) 32 :=
    Set.Ioo_subset_Icc_self (coord_mem_Ioo (mem_sdiff.mp (hB (mem_product.mp (hP hp)).1)).1)
  have hcoord2 {p : ℕ × ℕ} (hp : p ∈ Pr) : coord M p.2 ∈ Set.Icc (0 : ℝ) 32 :=
    Set.Ioo_subset_Icc_self (coord_mem_Ioo (hS (mem_product.mp (hP hp)).2))
  have hfiber (d : ℕ) (hd : d ∈ Pr.image len) :
      ∑ p ∈ Pr.filter (fun p => len p = d), cost p ≤ W d := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    let F := Pr.filter fun r => len r = len p
    change ∑ r ∈ F, cost r ≤ W (len p)
    have hpF : p ∈ F := mem_filter.mpr ⟨hp, rfl⟩
    by_cases hex : ∃ q ∈ F, q ≠ p
    · obtain ⟨q, hqF, hqp⟩ := hex
      obtain ⟨hq, hlen⟩ := mem_filter.mp hqF
      have partner {r : ℕ × ℕ} (hr : r ∈ F) (hrp : r ≠ p) :=
        hg p hp r (mem_filter.mp hr).1 hrp.symm (mem_filter.mp hr).2.symm
      have hq' := partner hqF hqp
      have hp' := hg q hq p hp hqp hlen
      have hF : F = {p, q} := by
        refine Subset.antisymm ?_ (insert_subset hpF (singleton_subset_iff.mpr hqF))
        intro r hr
        by_cases hrp : r = p
        · simp [hrp]
        · have hr' := partner hr hrp
          have hrq : r = q := Prod.ext (by exact_mod_cast hr'.1.trans hq'.1.symm)
            (by exact_mod_cast hr'.2.trans hq'.2.symm)
          simp [hrq]
      rw [hF, sum_pair hqp.symm]
      apply le_of_eq
      obtain ⟨hx, ha⟩ := mem_product.mp (hP hp)
      have hne : (p.2 : ℤ) ≠ p.1 := fun he =>
        (mem_sdiff.mp (hB hx)).2 ((show p.2 = p.1 by exact_mod_cast he) ▸ ha)
      have hginv : g q.1 = isoInv (g p.1) :=
        eq_isoInv_of_fix hne (by rw [← hq'.1, ← hp'.2]) (by rw [← hq'.2, ← hp'.1])
      have c1 : coord M q.1 = isoR (g p.1).1 (isoShift M (g p.1)) (coord M p.2) := by
        rw [hq'.1]
        exact (coord_iso M (g p.1) p.2).symm
      have c2 : coord M q.2 = isoR (g p.1).1 (isoShift M (g p.1)) (coord M p.1) := by
        rw [hq'.2]
        exact (coord_iso M (g p.1) p.1).symm
      have hsum := score_add_score P (g p.1).1 (r := isoShift M (g p.1)) (hcoord1 hp)
        (hcoord2 hp) (c1 ▸ hcoord1 hq) (c2 ▸ hcoord2 hq)
      have hcq : cost q = score P (isoR (g p.1).1 (isoShift M (g p.1)) (coord M p.2))
          (isoR (g p.1).1 (isoShift M (g p.1)) (coord M p.1)) (g p.1).1
          (if (g p.1).1 then isoShift M (g p.1) else -isoShift M (g p.1)) := by
        dsimp only [cost]
        rw [hginv, c1, c2, isoShift_isoInv]
        rfl
      rw [hcq]
      exact hsum.trans (hker p)
    · have hF : F = {p} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr hpF)
        intro q hq
        exact mem_singleton.mpr (by by_contra hne; exact hex ⟨q, hq, hne⟩)
      rw [hF, sum_singleton]
      exact hone p
  have hretained : ∑ p ∈ Pr, cost p ≤ missingWeight M S := by
    calc
      _ = ∑ d ∈ Pr.image len, ∑ p ∈ Pr.filter (fun p => len p = d), cost p :=
        (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem len hp) cost).symm
      _ ≤ ∑ d ∈ Pr.image len, W d := sum_le_sum hfiber
      _ ≤ missingWeight M S := by
        unfold missingWeight
        refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => kernel_nonneg _
        intro d hd
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
        obtain ⟨hx, ha⟩ := mem_product.mp (hP hp)
        obtain ⟨hxM, hxS⟩ := mem_sdiff.mp (hB hx)
        have hne : p.1 ≠ p.2 := fun he => hxS (he ▸ ha)
        have hxI := mem_Icc.mp hxM
        have haI := mem_Icc.mp (hS ha)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [len]; omega, by dsimp [len]; omega⟩, hD p hp⟩
  have hdiscarded : ∑ p ∈ (B ×ˢ S) \ Pr, cost p ≤ kernel 0 * ((B ×ˢ S) \ Pr).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => (hone p).trans (kernel_le_zero _)
  calc
    _ = ∑ p ∈ B ×ˢ S, cost p := (sum_product _ _ cost).symm
    _ = (∑ p ∈ (B ×ˢ S) \ Pr, cost p) + ∑ p ∈ Pr, cost p := (sum_sdiff hP).symm
    _ ≤ _ := by linarith only [hretained, hdiscarded]

end

end ErdosSwarm.Erdos530Gap75
