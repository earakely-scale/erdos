import Mathlib
import FormalConjectures.ErdosProblems.«999»

/-!
# Erdős #999: the easy direction of the Duffin–Schaeffer conjecture

FC `Erdos999.erdos_999.variants.easy_direction` (category `textbook`): if `f ≥ 0` and almost every
real `x` is approximable (infinitely many coprime `p / q` with `|x − p/q| < f(q)/q`), then
`∑ φ(q) f(q) / q` diverges.

Proof (first Borel–Cantelli lemma). Suppose the series converges. Then its terms tend to `0`, so
from some `Q` on `f(q)/q ≤ φ(q) f(q)/q < 1`. For `q ≥ Q` let `s q` be the set of `x` with a
coprime `p` and `|x − p/q| < f(q)/q`. On `[1, 2]` such a `p` lies in `(0, 3q)`, so `s q ∩ [1, 2]`
is covered by at most `4 φ(q)` intervals of length `2 f(q)/q` (`Nat.Ico_filter_coprime_le`), and
its measure is at most `8 φ(q) f(q)/q`. These are summable, so almost every `x ∈ [1, 2]` lies in
only finitely many `s q` (`MeasureTheory.ae_finite_setOfPred_mem`). But an approximable `x` lies
in infinitely many, and almost every `x` is approximable; so `[1, 2]` would be null.
-/

namespace ErdosSwarm.Erdos999

open MeasureTheory Filter Finset

/-- The term `φ(q) f(q) / q` of the series. -/
noncomputable def term (f : ℕ → ℝ) (q : ℕ) : ℝ := (Nat.totient q : ℝ) * f q / q

theorem term_nonneg {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) (q : ℕ) : 0 ≤ term f q := by
  unfold term
  have := hf q
  positivity

/-- For `q ≥ 1`, `f(q)/q ≤ φ(q) f(q)/q`. -/
theorem div_le_term {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) {q : ℕ} (hq : 0 < q) :
    f q / q ≤ term f q := by
  unfold term
  have h1 : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff_of_pos_right hq']
  nlinarith [hf q]

/-- The `q`-th set: points within `f(q)/q` of a reduced fraction `p / q` (only for `q ≥ Q`). -/
def approxSet (f : ℕ → ℝ) (Q q : ℕ) : Set ℝ :=
  {x | Q ≤ q ∧ 0 < q ∧ ∃ p : ℤ, Int.gcd p q = 1 ∧ |x - p / q| < f q / q}

/-- On `[1, 2]`, the `q`-th set is covered by the intervals around `p / q` with `p ∈ [0, 3q)`
coprime to `q`, provided `f(q)/q < 1`. -/
theorem approxSet_inter_subset {f : ℕ → ℝ} {Q q : ℕ} (hr : f q / q < 1) :
    approxSet f Q q ∩ Set.Icc 1 2 ⊆
      ⋃ p ∈ ((Ico 0 (0 + 3 * q)).filter (fun p => q.Coprime p)),
        Set.Ioo ((p : ℝ) / q - f q / q) ((p : ℝ) / q + f q / q) := by
  rintro x ⟨⟨-, hq, p, hpq, hx⟩, hx1, hx2⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [abs_sub_lt_iff] at hx
  have hp0 : (0 : ℝ) < p / q := by linarith
  have hp3 : (p : ℝ) / q < 3 := by linarith
  have hp0' : (0 : ℝ) < p := by
    have := (div_pos_iff_of_pos_right hq').mp hp0
    exact this
  have hp3' : (p : ℝ) < 3 * q := by
    rwa [div_lt_iff₀ hq'] at hp3
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0'
  have hpz3 : p < 3 * (q : ℤ) := by exact_mod_cast hp3'
  simp only [Set.mem_iUnion, mem_filter, mem_Ico, Set.mem_Ioo]
  refine ⟨p.toNat, ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩, ?_⟩
  · rw [Nat.Coprime, Nat.gcd_comm]
    rw [Int.gcd] at hpq
    have : p.natAbs = p.toNat := by omega
    rwa [this] at hpq
  · have hcast : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by
      have : ((p.toNat : ℤ)) = p := Int.toNat_of_nonneg hpz.le
      exact_mod_cast this
    rw [hcast]
    constructor <;> linarith

/-- The measure bound: `vol(s q ∩ [1, 2]) ≤ 8 φ(q) f(q) / q` when `f(q)/q < 1`. -/
theorem volume_approxSet_le {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) {Q q : ℕ} (hr : f q / q < 1) :
    volume (approxSet f Q q ∩ Set.Icc 1 2) ≤ ENNReal.ofReal (8 * term f q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : approxSet f Q 0 = ∅ := by
      ext x; simp [approxSet]
    simp [this]
  refine (measure_mono (approxSet_inter_subset hr)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Real.volume_Ioo]
  have hlen : ∀ p : ℕ, (p : ℝ) / q + f q / q - ((p : ℝ) / q - f q / q) = 2 * (f q / q) := by
    intro p; ring
  simp only [hlen, sum_const, nsmul_eq_mul]
  have hcount := Nat.Ico_filter_coprime_le (a := q) 0 (3 * q) hq.ne'
  have h3 : 3 * q / q = 3 := by
    rw [Nat.mul_div_assoc _ (dvd_refl q), Nat.div_self hq]
  rw [h3] at hcount
  have hr0 : 0 ≤ f q / q := div_nonneg (hf q) (Nat.cast_nonneg q)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hc : ((#{x ∈ Ico 0 (0 + 3 * q) | q.Coprime x} : ℕ) : ℝ) ≤ (Nat.totient q : ℝ) * 4 := by
    exact_mod_cast hcount
  have hterm : term f q = (Nat.totient q : ℝ) * (f q / q) := by
    unfold term; ring
  rw [hterm]
  have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 * (f q / q))
  nlinarith

/-- FC `Erdos999.erdos_999.variants.easy_direction`. -/
theorem easy_direction : type_of% @_root_.Erdos999.erdos_999.variants.easy_direction := by
  intro f hf h hsum
  -- From some `Q` on, the terms are below `1`.
  have hlim : Tendsto (fun q => term f q) atTop (nhds 0) := by
    have : Summable (fun q => term f q) := hsum
    exact this.tendsto_atTop_zero
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  set μ : Measure ℝ := volume.restrict (Set.Icc 1 2)
  -- Summable measures.
  have hμ : ∀ q, μ (approxSet f Q q) ≤ ENNReal.ofReal (8 * term f q) := by
    intro q
    rw [Measure.restrict_apply' measurableSet_Icc]
    by_cases hq : Q ≤ q ∧ 0 < q
    · exact volume_approxSet_le hf ((div_le_term hf hq.2).trans_lt (hQ q hq.1))
    · have : approxSet f Q q = ∅ := by
        ext x
        simp only [approxSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩
        exact hq ⟨h1, h2⟩
      simp [this]
  have hfin : ∑' q, μ (approxSet f Q q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hμ)
    have hs8 : Summable (fun q => 8 * term f q) := hsum.mul_left 8
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by have := term_nonneg hf q; positivity) hs8]
    exact ENNReal.ofReal_ne_top
  have hae := ae_finite_setOfPred_mem hfin
  have hae2 : ∀ᵐ x ∂μ, _root_.Erdos999.IsApproximable f x := ae_restrict_of_ae h
  have hnull : ∀ᵐ x ∂μ, False := by
    filter_upwards [hae, hae2] with x hx1 hx2
    refine Set.Infinite.mono ?_ (hx2.sdiff (Set.finite_lt_nat Q)) hx1
    rintro q ⟨⟨hq, p, hp, hx⟩, hQq⟩
    exact ⟨not_lt.mp hQq, hq, p, hp, hx⟩
  rw [ae_iff] at hnull
  simp only [not_false_eq_true, Set.ofPred_true] at hnull
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at hnull
  norm_num at hnull

end ErdosSwarm.Erdos999
