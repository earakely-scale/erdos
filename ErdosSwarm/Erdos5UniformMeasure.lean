import ErdosSwarm.Erdos5Limit

/-!
# A uniform measure bound from finite differences

Merikoski's four-point theorem and measure bound for normalized prime gaps are stated in
Formal Conjectures, Erdős #5, following J. Merikoski, *Limit points of normalized prime gaps*
(2020), Theorem 1 and Corollary 2. We prove the implication between those statements.

The argument applies to any set of real differences. At each step the least remaining point
of a compact set rules out one translate of an open set of forbidden differences. If the
compact set has more than `k` times the measure of that open set, this yields `k + 1` points
avoiding every forbidden forward difference.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ErdosSwarm.Erdos5

private theorem exists_tuple_avoiding_open {U : Set ℝ} (hU : IsOpen U) (n : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hvol : (n : ℝ≥0∞) * volume U < volume K) :
    ∃ β : Fin (n + 1) → ℝ, (∀ i, β i ∈ K) ∧ Monotone β ∧
      ∀ i j, i < j → β j - β i ∉ U := by
  induction n generalizing K with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (bot_le.trans_lt hvol).ne'
    exact ⟨fun _ => x, fun _ => hx, monotone_const, fun i j hij => by omega⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := hK.exists_isLeast
      (nonempty_of_measure_ne_zero (bot_le.trans_lt hvol).ne')
    let V := (fun y : ℝ => y - x) ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_id.sub continuous_const)
    have hVvol : volume V = volume U := by simp [V, sub_eq_add_neg]
    have hrem : (n : ℝ≥0∞) * volume U < volume (K \ V) := by
      by_contra! hsmall
      apply hvol.not_ge
      calc
        volume K ≤ volume (K ∩ V) + volume (K \ V) := measure_le_inter_add_sdiff _ _ _
        _ ≤ volume V + n * volume U := add_le_add (measure_mono inter_subset_right) hsmall
        _ = (n.succ : ℝ≥0∞) * volume U := by
          rw [hVvol, Nat.cast_succ, add_mul, one_mul, add_comm]
    obtain ⟨β, hβ, hmono, havoid⟩ := ih (hK.diff hV) hrem
    refine ⟨Fin.cons x β, Fin.forall_fin_succ.2 ⟨hx.1, fun i => (hβ i).1⟩, ?_, ?_⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => simp [Fin.le_zero_iff.mp hij]
      | succ j =>
        cases i using Fin.cases with
        | zero => exact hx.2 (hβ j).1
        | succ i => exact hmono (Fin.succ_le_succ_iff.mp hij)
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (hβ j).2
        | succ i => exact havoid i j (Fin.succ_lt_succ_iff.mp hij)

/-- If every nonnegative monotone `(k+1)`-tuple has a forward difference in `S`, then
`S` occupies at least a `1/k` fraction of each interval `[0,T]` in Lebesgue outer measure. -/
theorem ofReal_div_le_volume_of_finite_differences {S : Set ℝ} {k : ℕ} (hk : 0 < k)
    (hdiff : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) (T : ℝ) :
    ENNReal.ofReal (T / k) ≤ volume (S ∩ Icc 0 T) := by
  by_contra! hsmall
  obtain ⟨U, hsub, hU, hvol⟩ := (S ∩ Icc 0 T).exists_isOpen_lt_of_lt _ hsmall
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : (k : ℝ≥0∞) * volume U < volume (Icc 0 T) := calc
    (k : ℝ≥0∞) * volume U < k * ENNReal.ofReal (T / k) :=
      ENNReal.mul_lt_mul_right (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top _) hvol
    _ = volume (Icc 0 T) := by
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hkR.le, Real.volume_Icc, sub_zero]
      congr 1
      field_simp
  obtain ⟨β, hβ, hmono, havoid⟩ := exists_tuple_avoiding_open hU k isCompact_Icc h
  obtain ⟨i, j, hij, hmem⟩ := hdiff β (fun i => (hβ i).1) hmono
  exact havoid i j hij (hsub ⟨hmem, sub_nonneg.mpr (hmono hij.le),
    (sub_le_self _ (hβ i).1).trans (hβ j).2⟩)

/-- Merikoski's four-point difference theorem implies his uniform one-third measure bound. -/
theorem merikoski_measure_of_merikoski :
    (type_of% @_root_.Erdos5.erdos_5.variants.merikoski) →
      (type_of% @_root_.Erdos5.erdos_5.variants.merikoski_measure) := by
  intro h T _
  exact ofReal_div_le_volume_of_finite_differences (k := 3) (by decide) (fun β _ => h β) T

end ErdosSwarm.Erdos5
