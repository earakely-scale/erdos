import ErdosSwarm.Erdos232Basic
import ErdosSwarm.Erdos232Discs
import ErdosSwarm.Erdos232Third

/-!
# Erdős Problem 232: the hexagonal lower bound `π / (8√3) ≤ m₁`

FC `erdos_232.variants.hexagonal_lower_bound` states `π / (8√3) ≤ m₁`: take the open discs of
radius `1 / 2` about the points `(2a + b, √3 b)` of a hexagonal lattice with minimal distance `2`
([ACMVZ23, Section 1]). Distinct centres are at least `2` apart, since
`(2a + b)² + 3b² = 4(a² + ab + b²) ≥ 4` (`two_le_dist_cen`), so the union `hexSet` avoids unit
distances by the accepted `unitDistanceAvoiding_iUnion_ball` (`ErdosSwarm/Erdos232Discs.lean`).

Density without lattice-point counting: the half-open rectangles
`rect (m, k) = [2m - 1/2, 2m + 3/2) × [2√3k - 1/2, 2√3k + 2√3 - 1/2)` tile the plane
(`rect_disjoint`, `mem_rect_floor`). Each has area `4√3` (`volume_rect`) and contains the two
whole discs about `(2m, 2√3k)` and `(2m + 1, √3(2k + 1))`, so
`(π / (8√3)) λ(rect q) ≤ λ(hexSet ∩ rect q)` (`mul_volume_rect_le`). The rectangles inside
`B_R` cover `B_{R-4}` (`rect_subset_ball`), which gives
`(π / (8√3)) λ(B_{R-4}) ≤ λ(hexSet ∩ B_R)` (`mul_volume_ball_le`), hence
`ballDensity hexSet R ≥ (π / (8√3)) ((R - 4) / R)²` and `π / (8√3) ≤ upperDensity hexSet`.
The set is open, hence measurable, and `m₁ ≤ 1/3` (`ErdosSwarm/Erdos232Third.lean`) bounds the
supremum, so `hexagonal_lower_bound : π / (8√3) ≤ m₁`. Definitions are FC's `Erdos232.ballDensity`,
`Erdos232.upperDensity`, `Erdos232.m₁` and `Erdos214.UnitDistanceAvoiding`.
-/

open MeasureTheory Filter Topology Metric Function

namespace ErdosSwarm.Erdos232.Hexagonal

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The hexagonal lattice point `(2a + b, √3 b)` (minimal distance `2`). -/
noncomputable def cen (z : ℤ × ℤ) : P := !₂[2 * z.1 + z.2, √3 * z.2]

/-- The union of the open discs of radius `1 / 2` about the hexagonal lattice points. -/
def hexSet : Set P := ⋃ z, ball (cen z) (1 / 2)

lemma cen_apply_zero (z : ℤ × ℤ) : cen z 0 = 2 * z.1 + z.2 := by simp [cen]

lemma cen_apply_one (z : ℤ × ℤ) : cen z 1 = √3 * z.2 := by simp [cen]

lemma sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

lemma one_lt_sqrt3 : 1 < √3 := by
  have := sqrt3_sq
  nlinarith [sqrt3_pos]

/-- Distinct hexagonal lattice points are at least `2` apart. -/
lemma two_le_dist_cen {z w : ℤ × ℤ} (h : z ≠ w) : 2 ≤ dist (cen z) (cen w) := by
  have hQ : (1 : ℤ) ≤ (z.1 - w.1) ^ 2 + (z.1 - w.1) * (z.2 - w.2) + (z.2 - w.2) ^ 2 := by
    have hne : z.1 - w.1 ≠ 0 ∨ z.2 - w.2 ≠ 0 := by
      by_contra! hc
      exact h (Prod.ext (by omega) (by omega))
    have hpos : 0 < (z.1 - w.1) ^ 2 + (z.1 - w.1) * (z.2 - w.2) + (z.2 - w.2) ^ 2 := by
      rcases hne with hne | hne
      · have := pow_pos (abs_pos.2 hne) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (2 * (z.2 - w.2) + (z.1 - w.1))]
      · have := pow_pos (abs_pos.2 hne) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (2 * (z.1 - w.1) + (z.2 - w.2))]
    omega
  have hQ' : (1 : ℝ) ≤ ((z.1 : ℝ) - w.1) ^ 2 + ((z.1 : ℝ) - w.1) * ((z.2 : ℝ) - w.2) +
      ((z.2 : ℝ) - w.2) ^ 2 := by exact_mod_cast hQ
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, cen_apply_zero, cen_apply_zero, cen_apply_one,
    cen_apply_one, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have e : (√3 * (z.2 : ℝ) - √3 * w.2) ^ 2 = 3 * ((z.2 : ℝ) - w.2) ^ 2 := by
    rw [← mul_sub, mul_pow, sqrt3_sq]
  rw [Real.le_sqrt' (by norm_num), e]
  nlinarith [hQ']

theorem unitDistanceAvoiding_hexSet : Erdos214.UnitDistanceAvoiding hexSet :=
  unitDistanceAvoiding_iUnion_ball cen fun _ _ h => two_le_dist_cen h

theorem isOpen_hexSet : IsOpen hexSet := isOpen_iUnion fun _ => isOpen_ball

lemma measurableSet_hexSet : MeasurableSet hexSet := isOpen_hexSet.measurableSet

/-- Lower corner of the tiling rectangle `rect q`. -/
noncomputable def lo (q : ℤ × ℤ) : Fin 2 → ℝ := ![2 * q.1 - 1 / 2, 2 * √3 * q.2 - 1 / 2]

/-- Upper corner of the tiling rectangle `rect q`. -/
noncomputable def hi (q : ℤ × ℤ) : Fin 2 → ℝ := ![2 * q.1 + 3 / 2, 2 * √3 * q.2 + 2 * √3 - 1 / 2]

/-- The half-open rectangle `[2m - 1/2, 2m + 3/2) × [2√3k - 1/2, 2√3k + 2√3 - 1/2)`. -/
def rect (q : ℤ × ℤ) : Set P := WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Ico (lo q i) (hi q i)

lemma mem_rect {q : ℤ × ℤ} {x : P} :
    x ∈ rect q ↔ (2 * q.1 - 1 / 2 ≤ x 0 ∧ x 0 < 2 * q.1 + 3 / 2) ∧
      (2 * √3 * q.2 - 1 / 2 ≤ x 1 ∧ x 1 < 2 * √3 * q.2 + 2 * √3 - 1 / 2) := by
  simp [rect, Set.mem_pi, Fin.forall_fin_two, lo, hi]

lemma measurableSet_rect (q : ℤ × ℤ) : MeasurableSet (rect q) :=
  (PiLp.volume_preserving_ofLp (Fin 2)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma volume_rect (q : ℤ × ℤ) : volume (rect q) = ENNReal.ofReal (4 * √3) := by
  rw [rect, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico,
    Fin.prod_univ_two, ← ENNReal.ofReal_mul (by norm_num [lo, hi])]
  congr 1
  simp [lo, hi]
  ring

/-- The rectangles are pairwise disjoint. -/
lemma rect_disjoint : Pairwise (Disjoint on rect) := by
  intro q q' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  rw [mem_rect] at hx hx'
  apply hne
  have h1 : (q.1 : ℝ) < q'.1 + 1 := by linarith [hx.1.1, hx'.1.2]
  have h1' : (q'.1 : ℝ) < q.1 + 1 := by linarith [hx'.1.1, hx.1.2]
  have h2 : (q.2 : ℝ) < q'.2 + 1 := by
    by_contra! hc
    nlinarith [sqrt3_pos, hx.2.1, hx'.2.2]
  have h2' : (q'.2 : ℝ) < q.2 + 1 := by
    by_contra! hc
    nlinarith [sqrt3_pos, hx'.2.1, hx.2.2]
  have i1 : q.1 < q'.1 + 1 := by exact_mod_cast h1
  have i1' : q'.1 < q.1 + 1 := by exact_mod_cast h1'
  have i2 : q.2 < q'.2 + 1 := by exact_mod_cast h2
  have i2' : q'.2 < q.2 + 1 := by exact_mod_cast h2'
  exact Prod.ext (by omega) (by omega)

/-- Every point lies in the rectangle indexed by its rounded-down coordinates. -/
lemma mem_rect_floor (x : P) :
    x ∈ rect (⌊(x 0 + 1 / 2) / 2⌋, ⌊(x 1 + 1 / 2) / (2 * √3)⌋) := by
  have hs := sqrt3_pos
  have a1 := Int.floor_le ((x 0 + 1 / 2) / 2)
  have a2 := Int.lt_floor_add_one ((x 0 + 1 / 2) / 2)
  have b1 := Int.floor_le ((x 1 + 1 / 2) / (2 * √3))
  have b2 := Int.lt_floor_add_one ((x 1 + 1 / 2) / (2 * √3))
  rw [le_div_iff₀ (by norm_num)] at a1
  rw [div_lt_iff₀ (by norm_num)] at a2
  rw [le_div_iff₀ (by positivity)] at b1
  rw [div_lt_iff₀ (by positivity)] at b2
  rw [mem_rect]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma sub_apply_zero (x y : P) : (x - y) 0 = x 0 - y 0 := by simp

lemma sub_apply_one (x y : P) : (x - y) 1 = x 1 - y 1 := by simp

/-- A rectangle meeting `B_{R-4}` lies inside `B_R`. -/
lemma rect_subset_ball {q : ℤ × ℤ} {x : P} {R : ℝ} (hx : x ∈ rect q) (hxR : ‖x‖ < R - 4) :
    rect q ⊆ ball 0 R := by
  intro y hy
  rw [mem_rect] at hx hy
  have h3 := sqrt3_sq
  have hs := sqrt3_pos
  have d0 : (y 0 - x 0) ^ 2 < 4 := by nlinarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
  have d1 : (y 1 - x 1) ^ 2 < 12 := by nlinarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  have hn : ‖y - x‖ ^ 2 < 16 := by
    rw [norm_sq_eq, sub_apply_zero, sub_apply_one]
    linarith
  have hn' : ‖y - x‖ < 4 := by nlinarith [norm_nonneg (y - x)]
  rw [mem_ball_zero_iff]
  calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
    _ < R := by linarith

/-- A point less than `1 / 2` from `c` has both coordinates within `1 / 2` of those of `c`. -/
lemma coords_of_dist_lt {y c : P} (h : dist y c < 1 / 2) :
    (y 0 - c 0 < 1 / 2 ∧ c 0 - y 0 < 1 / 2) ∧ (y 1 - c 1 < 1 / 2 ∧ c 1 - y 1 < 1 / 2) := by
  rw [dist_eq_norm] at h
  have hn := norm_sq_eq (y - c)
  rw [sub_apply_zero, sub_apply_one] at hn
  have h2 : ‖y - c‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (y - c)]
  have e0 : (y 0 - c 0) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (y 1 - c 1)]
  have e1 : (y 1 - c 1) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (y 0 - c 0)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The first disc in `rect q`, about `(2m, 2√3k)`. -/
lemma ball_one_subset_rect (q : ℤ × ℤ) : ball (cen (q.1 - q.2, 2 * q.2)) (1 / 2) ⊆ rect q := by
  intro y hy
  have h := coords_of_dist_lt hy
  rw [cen_apply_zero, cen_apply_one] at h
  push_cast at h
  rw [mem_rect]
  have := one_lt_sqrt3
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The second disc in `rect q`, about `(2m + 1, √3(2k + 1))`. -/
lemma ball_two_subset_rect (q : ℤ × ℤ) :
    ball (cen (q.1 - q.2, 2 * q.2 + 1)) (1 / 2) ⊆ rect q := by
  intro y hy
  have h := coords_of_dist_lt hy
  rw [cen_apply_zero, cen_apply_one] at h
  push_cast at h
  rw [mem_rect]
  have := one_lt_sqrt3
  refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Each rectangle has `hexSet`-density `π / (8√3)`: it holds two whole discs of area `π / 4`. -/
lemma mul_volume_rect_le (q : ℤ × ℤ) :
    ENNReal.ofReal (Real.pi / (8 * √3)) * volume (rect q) ≤ volume (hexSet ∩ rect q) := by
  set c₁ := cen (q.1 - q.2, 2 * q.2)
  set c₂ := cen (q.1 - q.2, 2 * q.2 + 1)
  have hne : ((q.1 - q.2, 2 * q.2) : ℤ × ℤ) ≠ (q.1 - q.2, 2 * q.2 + 1) := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have hdisj : Disjoint (ball c₁ (1 / 2)) (ball c₂ (1 / 2)) :=
    ball_disjoint_ball (by linarith [two_le_dist_cen hne])
  have hsub : ball c₁ (1 / 2) ∪ ball c₂ (1 / 2) ⊆ hexSet ∩ rect q := by
    refine Set.union_subset (Set.subset_inter ?_ (ball_one_subset_rect q))
      (Set.subset_inter ?_ (ball_two_subset_rect q))
    · exact Set.subset_iUnion (fun z => ball (cen z) (1 / 2)) _
    · exact Set.subset_iUnion (fun z => ball (cen z) (1 / 2)) _
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_union hdisj measurableSet_ball, EuclideanSpace.volume_ball_fin_two,
    EuclideanSpace.volume_ball_fin_two,
    volume_rect, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  field_simp
  ring

/-- `(π / (8√3)) λ(B_{R-4}) ≤ λ(hexSet ∩ B_R)`. -/
lemma mul_volume_ball_le (R : ℝ) :
    ENNReal.ofReal (Real.pi / (8 * √3)) * volume (ball (0 : P) (R - 4)) ≤
      volume (hexSet ∩ ball 0 R) := by
  set κ := ENNReal.ofReal (Real.pi / (8 * √3))
  let I := {q : ℤ × ℤ // rect q ⊆ ball 0 R}
  have hcov : ball (0 : P) (R - 4) ⊆ ⋃ i : I, rect i.1 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hq := mem_rect_floor x
    exact Set.mem_iUnion.2 ⟨⟨_, rect_subset_ball hq hx⟩, hq⟩
  have hdisj : Pairwise (Disjoint on fun i : I => hexSet ∩ rect i.1) := by
    intro i j hij
    exact (rect_disjoint (fun h => hij (Subtype.ext h))).mono Set.inter_subset_right
      Set.inter_subset_right
  calc κ * volume (ball (0 : P) (R - 4)) ≤ κ * volume (⋃ i : I, rect i.1) := by
        gcongr
    _ ≤ κ * ∑' i : I, volume (rect i.1) := by
        gcongr
        exact measure_iUnion_le _
    _ = ∑' i : I, κ * volume (rect i.1) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' i : I, volume (hexSet ∩ rect i.1) := ENNReal.tsum_le_tsum fun i => mul_volume_rect_le _
    _ = volume (⋃ i : I, hexSet ∩ rect i.1) :=
        (measure_iUnion hdisj fun i => measurableSet_hexSet.inter (measurableSet_rect _)).symm
    _ ≤ volume (hexSet ∩ ball 0 R) := by
        refine measure_mono (Set.iUnion_subset fun i => ?_)
        exact Set.inter_subset_inter_right _ i.2

/-- `ballDensity hexSet R ≥ (π / (8√3)) ((R - 4) / R)²` for `R > 4`. -/
lemma ballDensity_ge {R : ℝ} (hR : 4 < R) :
    Real.pi / (8 * √3) * ((R - 4) / R) ^ 2 ≤ Erdos232.ballDensity hexSet R := by
  have hc : 0 < (volume (ball (0 : P) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hfin : volume (hexSet ∩ ball (0 : P) R) ≠ ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top |>.ne
  have h := ENNReal.toReal_mono hfin (mul_volume_ball_le R)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    volume_ball_toReal (by linarith)] at h
  unfold Erdos232.ballDensity
  rw [volume_ball_toReal (by linarith), le_div_iff₀ (by positivity)]
  have e : Real.pi / (8 * √3) * ((R - 4) / R) ^ 2 * (R ^ 2 * (volume (ball (0 : P) 1)).toReal) =
      Real.pi / (8 * √3) * ((R - 4) ^ 2 * (volume (ball (0 : P) 1)).toReal) := by
    field_simp
  rw [e]
  exact h

/-- The hexagonal disc packing has upper density at least `π / (8√3)`. -/
theorem le_upperDensity_hexSet : Real.pi / (8 * √3) ≤ Erdos232.upperDensity hexSet := by
  set κ := Real.pi / (8 * √3)
  have ht : Tendsto (fun R : ℝ => κ * ((R - 4) / R) ^ 2) atTop (𝓝 κ) := by
    have h1 : Tendsto (fun R : ℝ => 1 - 4 * R⁻¹) atTop (𝓝 1) := by
      simpa using
        ((tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul 4).const_sub 1
    have h2 : Tendsto (fun R : ℝ => κ * (1 - 4 * R⁻¹) ^ 2) atTop (𝓝 (κ * 1 ^ 2)) :=
      tendsto_const_nhds.mul (h1.pow 2)
    simp only [one_pow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    congr 2
    field_simp
  have hb : IsBoundedUnder (· ≤ ·) atTop (Erdos232.ballDensity hexSet) :=
    isBoundedUnder_of ⟨1, ballDensity_le_one hexSet⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : κ - ε < κ := by linarith
  have : κ - ε ≤ Erdos232.upperDensity hexSet := by
    refine le_limsup_of_frequently_le (Eventually.frequently ?_) hb
    filter_upwards [eventually_gt_atTop (4 : ℝ), ht.eventually (lt_mem_nhds hlt)] with R hR hR'
    exact hR'.le.trans (ballDensity_ge hR)
  linarith

/-- FC `erdos_232.variants.hexagonal_lower_bound`: `π / (8√3) ≤ m₁`. -/
theorem hexagonal_lower_bound : Real.pi / (8 * Real.sqrt 3) ≤ Erdos232.m₁ := by
  refine le_upperDensity_hexSet.trans (le_csSup ⟨1 / 3, ?_⟩
    ⟨hexSet, measurableSet_hexSet.nullMeasurableSet, unitDistanceAvoiding_hexSet, rfl⟩)
  rintro d ⟨A, hA, hfree, rfl⟩
  exact upperDensity_le_third hA hfree

end ErdosSwarm.Erdos232.Hexagonal
