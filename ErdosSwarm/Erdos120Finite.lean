import FormalConjectures.ErdosProblems.«120»

/-!
# Erdős Problem 120: finite sets (Steinhaus)

`Erdos120.Erdos120For A` says that some measurable `E ⊆ ℝ` of positive measure contains no
affine copy `a • A + b` (`a ≠ 0`). For finite `A` this fails (Steinhaus): every measurable set of
positive measure contains a homothetic copy `t • A + b` with `t > 0` (`exists_homothetic_subset`).

Proof. Take a Lebesgue density point `x` of `E` (Besicovitch's density theorem). Let `k = |A|` and
pick `r > 0` with `|J \ E| < |J| / (2 (k + 1))` for `J = [x - r, x + r]`. Scale `A` by `t > 0` into
`[-r/2, r/2]`, and let `I = [x - r/2, x + r/2]`. For `a ∈ A`, the set of `b ∈ I` with
`b + t a ∉ E` lies in the translate `(J \ E) - t a`, of measure `|J \ E|`. These `k` bad sets have
total measure `< k · 2r / (2 (k + 1)) < r = |I|`, so some `b ∈ I` avoids all of them, and then
`t a + b ∈ E` for every `a ∈ A`.
-/

namespace ErdosSwarm.Erdos120Finite

open Set MeasureTheory Filter Topology Metric

/-- Steinhaus: a measurable set of positive measure contains a positive homothetic copy of every
finite set. -/
theorem exists_homothetic_subset {E : Set ℝ} (hEm : MeasurableSet E) (hE : 0 < volume E)
    (A : Finset ℝ) : ∃ t b : ℝ, 0 < t ∧ ∀ a ∈ A, t * a + b ∈ E := by
  classical
  -- a density point of `E`
  have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) E
  have hne : (volume.restrict E) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact hE.ne'
  have : (ae (volume.restrict E)).NeBot := ae_neBot.mpr hne
  obtain ⟨x, hx⟩ := hae.exists
  set k : ℕ := A.card with hk
  set ε : ℝ := 1 / (2 * ((k : ℝ) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hx' : Tendsto (fun r => (volume (E ∩ closedBall x r) / volume (closedBall x r)).toReal)
      (𝓝[>] 0) (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx
    rw [ENNReal.toReal_one] at this
    exact this
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      1 - ε < (volume (E ∩ closedBall x r) / volume (closedBall x r)).toReal ∧ 0 < r :=
    (hx'.eventually (lt_mem_nhds (by linarith))).and self_mem_nhdsWithin
  obtain ⟨r, hr1, hr0⟩ := hev.exists
  set J := closedBall x r with hJ
  have hJvol : volume J = ENNReal.ofReal (2 * r) := Real.volume_closedBall x r
  have hEJ_fin : volume (E ∩ J) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hJvol]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  set m : ℝ := (volume (E ∩ J)).toReal with hm
  have hm_gt : (1 - ε) * (2 * r) < m := by
    rw [ENNReal.toReal_div, hJvol, ENNReal.toReal_ofReal (by positivity)] at hr1
    rwa [lt_div_iff₀ (by positivity)] at hr1
  -- the measure of `J \ E`
  have hsplit := measure_sdiff_add_inter (μ := volume) J hEm
  have hJE_fin : volume (J \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hJvol]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  set d : ℝ := (volume (J \ E)).toReal with hd
  have hd_eq : d + m = 2 * r := by
    have := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hJE_fin (by rwa [inter_comm])] at this
    rw [hJvol, ENNReal.toReal_ofReal (by positivity), inter_comm] at this
    linarith
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_lt : d < ε * (2 * r) := by linarith
  have hkd : (k : ℝ) * d < r := by
    have h1 : (k : ℝ) * d ≤ k * (ε * (2 * r)) :=
      mul_le_mul_of_nonneg_left hd_lt.le (Nat.cast_nonneg _)
    have h2 : (k : ℝ) * (ε * (2 * r)) = k / (k + 1) * r := by
      rw [hεdef]; field_simp
    have h3 : (k : ℝ) / (k + 1) * r < r := by
      have : (k : ℝ) / (k + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    linarith
  -- scale `A` into `[-r/2, r/2]`
  set M : ℝ := ∑ a ∈ A, |a| + 1 with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ a ∈ A, |a| := Finset.sum_nonneg (fun a _ => abs_nonneg a)
    linarith
  have haM : ∀ a ∈ A, |a| ≤ M := by
    intro a ha
    have : |a| ≤ ∑ a ∈ A, |a| :=
      Finset.single_le_sum (f := fun a => |a|) (fun a _ => abs_nonneg a) ha
    linarith
  set t : ℝ := r / (2 * M) with ht
  have ht0 : 0 < t := by positivity
  have hta : ∀ a ∈ A, |t * a| ≤ r / 2 := by
    intro a ha
    rw [abs_mul, abs_of_pos ht0, ht]
    calc r / (2 * M) * |a| ≤ r / (2 * M) * M :=
          mul_le_mul_of_nonneg_left (haM a ha) (by positivity)
      _ = r / 2 := by field_simp
  -- bad sets
  set B : ℝ → Set ℝ := fun a => (fun b => b + t * a) ⁻¹' (J \ E) with hB
  have hBvol : ∀ a, volume (B a) = volume (J \ E) := fun a =>
    measure_preimage_add_right volume (t * a) (J \ E)
  set I := closedBall x (r / 2) with hI
  have hIvol : volume I = ENNReal.ofReal r := by
    rw [hI, Real.volume_closedBall]; congr 1; ring
  have hnot : ¬ I ⊆ ⋃ a ∈ A, B a := by
    intro hsub
    have h1 : volume I ≤ ∑ a ∈ A, volume (B a) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le A B)
    simp only [hBvol, Finset.sum_const, nsmul_eq_mul] at h1
    rw [hIvol, ← ENNReal.ofReal_toReal hJE_fin, ← hk, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  obtain ⟨b, hbI, hbB⟩ := not_subset.mp hnot
  refine ⟨t, b, ht0, fun a ha => ?_⟩
  have hbJ : b + t * a ∈ J := by
    rw [hJ, mem_closedBall, Real.dist_eq]
    rw [hI, mem_closedBall, Real.dist_eq] at hbI
    have := hta a ha
    calc |b + t * a - x| = |(b - x) + t * a| := by ring_nf
      _ ≤ |b - x| + |t * a| := abs_add_le _ _
      _ ≤ r / 2 + r / 2 := add_le_add hbI this
      _ = r := by ring
  have hnB : b ∉ B a := fun h => hbB (mem_biUnion ha h)
  have : b + t * a ∈ E := by
    by_contra hE'
    exact hnB ⟨hbJ, hE'⟩
  simpa [add_comm] using this

/-- **Erdős #120, finite sets** (Steinhaus): for finite `A`, every measurable set of positive
measure contains an affine copy `a • A + b` with `a ≠ 0`. -/
theorem erdos_120_finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120.Erdos120For A := by
  rintro ⟨E, hEm, hEpos, hE⟩
  obtain ⟨t, b, ht, hmem⟩ := exists_homothetic_subset hEm hEpos h.toFinset
  apply hE t b ht.ne'
  rintro _ ⟨y, hy, rfl⟩
  exact hmem y (h.mem_toFinset.mpr hy)

end ErdosSwarm.Erdos120Finite
