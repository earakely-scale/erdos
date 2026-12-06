import ErdosSwarm.Erdos530BinaryRestriction

/-!
# Binary class density near the Sidon lower bound for Erdős problem 530

Corollary 4 of `experiments/erdos530/lower-middle-energy2/binary-projection/NOTES.md`
compares the largest binary class count of a restriction with the largest cardinality
of a strict Sidon subset. A class density above `4 / (27 * coefficient ^ 2)` gives a
fixed gain over `2 / (3 * √3)`. This also bounds the limsup of the class density along
any sequence approaching that Sidon coefficient.
-/

namespace ErdosSwarm.Erdos530BinaryRestriction

open Finset Filter Erdos530SymbolSpace
open scoped Topology

/-- The maximum over all restrictions, with the binary symbols recomputed on each one. -/
noncomputable def maxBinaryClassCount {α : Type*} [AddCommMonoid α] (A : Finset α) : ℕ :=
  A.powerset.sup (classCount (ZMod 2))

theorem coefficient_pos : 0 < coefficient := by
  have hx : 0 < cubicRoot := by linarith [cubicRoot_mem.1]
  have hx' : cubicRoot < 1 := by linarith [cubicRoot_mem.2]
  exact div_pos (sub_pos.mpr hx') (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hx hx')))

private theorem universal_coefficient_sq : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- A positive excess in binary class density gives a strictly larger Sidon coefficient. -/
theorem baseline_lt_binary_gain {ε : ℝ} (hε : 0 < ε) :
    2 / (3 * Real.sqrt 3) < Real.sqrt (4 / 27 + coefficient ^ 2 * ε) :=
  Real.lt_sqrt_of_sq_lt (universal_coefficient_sq.trans_lt
    (lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos coefficient_pos) hε)))

/-- The finite gain in Corollary 4. For a restriction `B ⊆ A`, take `N = A.card`.
The witness lies in `B`, whose own symbols enter the hypothesis. -/
theorem exists_sidon_subset_of_binary_density (B : Finset ℝ) {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hdensity : (4 / (27 * coefficient ^ 2) + ε) * N ≤ (classCount (ZMod 2) B : ℝ)) :
    ∃ S ⊆ B, IsSidon (S : Set ℝ) ∧
      Real.sqrt (4 / 27 + coefficient ^ 2 * ε) * Real.sqrt N ≤ S.card := by
  obtain ⟨S, hSB, hs, hcard⟩ :=
    exists_sidon_subset_real_of_binary_classes (Subset.rfl : B ⊆ B)
  have hscale : (4 / 27 + coefficient ^ 2 * ε) * N =
      coefficient ^ 2 * ((4 / (27 * coefficient ^ 2) + ε) * N) := by
    field_simp [coefficient_pos.ne']
  refine ⟨S, hSB, hs, ?_⟩
  calc
    _ = Real.sqrt ((4 / 27 + coefficient ^ 2 * ε) * N) := (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (coefficient ^ 2 * (classCount (ZMod 2) B : ℝ)) := by
      rw [hscale]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdensity (sq_nonneg _))
    _ = coefficient * Real.sqrt (classCount (ZMod 2) B) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq coefficient_pos.le]
    _ ≤ _ := hcard

/-- Squaring the extraction bound at a maximizing restriction compares the two finite maxima. -/
theorem coefficient_sq_mul_maxBinaryClassCount_le (A : Finset ℝ) :
    coefficient ^ 2 * (maxBinaryClassCount A : ℝ) ≤ (A.maxSidonSubsetCard : ℝ) ^ 2 := by
  obtain ⟨B, hB, hmax⟩ := A.powerset.exists_mem_eq_sup A.powerset_nonempty (classCount (ZMod 2))
  obtain ⟨S, hSA, hs, hcard⟩ := exists_sidon_subset_real_of_binary_classes (mem_powerset.mp hB)
  have hS : S.card ≤ A.maxSidonSubsetCard :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hSA, hs⟩)
  have hsquared := pow_le_pow_left₀ (mul_nonneg coefficient_pos.le (Real.sqrt_nonneg _))
    (hcard.trans (Nat.cast_le.mpr hS)) 2
  rw [maxBinaryClassCount, hmax]
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using hsquared

/-- The binary class density cap for sequences of finite real sets approaching
`2 / (3 * √3)` in normalized strict Sidon maximum. -/
theorem limsup_maxBinaryClassCount_div_card_le (A : ℕ → Finset ℝ)
    (hcard : Tendsto (fun n => (A n).card) atTop atTop)
    (hsidon : Tendsto (fun n => ((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card)
      atTop (𝓝 (2 / (3 * Real.sqrt 3)))) :
    limsup (fun n => (maxBinaryClassCount (A n) : ℝ) / (A n).card) atTop ≤
      4 / (27 * coefficient ^ 2) := by
  have hlimit := (hsidon.pow 2).div_const (coefficient ^ 2)
  rw [universal_coefficient_sq, div_div] at hlimit
  have hle : (fun n => (maxBinaryClassCount (A n) : ℝ) / (A n).card) ≤ᶠ[atTop]
      fun n => (((A n).maxSidonSubsetCard : ℝ) / Real.sqrt (A n).card) ^ 2 / coefficient ^ 2 := by
    filter_upwards [hcard.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
    have hN : (0 : ℝ) < (A n).card := Nat.cast_pos.mpr hn
    rw [div_pow, Real.sq_sqrt hN.le, div_right_comm]
    apply (div_le_div_iff_of_pos_right hN).mpr
    exact (le_div_iff₀' (sq_pos_of_pos coefficient_pos)).mpr
      (coefficient_sq_mul_maxBinaryClassCount_le _)
  have hlower := isCoboundedUnder_le_of_le atTop (x := 0) fun n =>
    show 0 ≤ (maxBinaryClassCount (A n) : ℝ) / (A n).card by positivity
  exact (limsup_le_limsup hle hlower hlimit.isBoundedUnder_le).trans_eq hlimit.limsup_eq

/-- Rational polynomial signs isolate the cubic root. Two degree-13 Taylor sums bound
its logarithm closely enough to certify the density cap. -/
theorem coefficient_bounds : 0.58454451428 < coefficient ∧ coefficient < 0.58454451431 := by
  have hx : 0 < cubicRoot := by linarith [cubicRoot_mem.1]
  have xlo : (0.5436890126920 : ℝ) < cubicRoot := by
    by_contra! h
    have hp : cubicRoot + cubicRoot ^ 2 + cubicRoot ^ 3 ≤
        0.5436890126920 + 0.5436890126920 ^ 2 + 0.5436890126920 ^ 3 := by gcongr
    rw [cubicRoot_equation] at hp
    norm_num at hp
  have xhi : cubicRoot < (0.5436890126921 : ℝ) := by
    by_contra! h
    have hp : 0.5436890126921 + 0.5436890126921 ^ 2 + 0.5436890126921 ^ 3 ≤
        cubicRoot + cubicRoot ^ 2 + cubicRoot ^ 3 := by gcongr
    rw [cubicRoot_equation] at hp
    norm_num at hp
  have left : 0.5436890126921 < Real.exp (-0.60937786343) := by
    have h := (abs_le.mp (Real.exp_bound (x := -0.60937786343)
      (by norm_num) (n := 14) (by decide))).1
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have right : Real.exp (-0.60937786344) < 0.5436890126920 := by
    have h := (abs_le.mp (Real.exp_bound (x := -0.60937786344)
      (by norm_num) (n := 14) (by decide))).2
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have tlo := (Real.log_lt_iff_lt_exp hx).mpr (xhi.trans left)
  have thi := (Real.lt_log_iff_exp_lt hx).mpr (right.trans xlo)
  have h0 : 0 < -Real.log cubicRoot := by linarith
  have sqr := Real.sq_sqrt h0.le
  have hlo : 0.780626583860 < Real.sqrt (-Real.log cubicRoot) := by
    nlinarith only [sqr, tlo, Real.sqrt_nonneg (-Real.log cubicRoot)]
  have hhi : Real.sqrt (-Real.log cubicRoot) < 0.780626583868 := by
    nlinarith only [sqr, thi, Real.sqrt_nonneg (-Real.log cubicRoot)]
  rw [coefficient, lt_div_iff₀ (Real.sqrt_pos.mpr h0), div_lt_iff₀ (Real.sqrt_pos.mpr h0)]
  constructor <;> linarith only [xlo, xhi, hlo, hhi]

/-- Strict rational endpoints for the cap in Corollary 4. -/
theorem binary_density_cap_bounds :
    0.4335718212 < 4 / (27 * coefficient ^ 2) ∧
      4 / (27 * coefficient ^ 2) < 0.4335718214 := by
  have hden : 0 < 27 * coefficient ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos coefficient_pos)
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith only [pow_le_pow_left₀ coefficient_pos.le coefficient_bounds.2.le 2]
  · apply (div_lt_iff₀ hden).mpr
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.58454451428)
      coefficient_bounds.1.le 2]

end ErdosSwarm.Erdos530BinaryRestriction
