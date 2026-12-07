import ErdosSwarm.Erdos252Prefix
import Mathlib.Analysis.Real.Sqrt

/-!
# The two lowest factorial tails in Erdős problem 252

Along all natural cutoffs `p`, the scaled tail for `σ₀` tends to zero and the tail
for `σ₁` differs from `σ₁(p)/p` by a quantity tending to zero. Pairing divisors
bounds the first two terms. The remaining terms are dominated by the previously
proved remainder for `σ₂`. At prime multiples `p = d*q` the second tail therefore
tends to `σ₁(d)/d` for every fixed positive `d`.
-/

namespace ErdosSwarm.Erdos252

open Filter Finset
open scoped Nat ArithmeticFunction.sigma Topology

private theorem sigma_zero_le_two_sqrt (n : ℕ) : (σ 0 n : ℝ) ≤ 2 * Real.sqrt n := by
  let small := Icc 1 n.sqrt
  have cover : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_mem_divisors hd
    rcases Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hdvd).symm with h | h
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdpos, h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n / d,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le hd) hdpos, h⟩,
        Nat.div_div_self hdvd (Nat.ne_zero_of_mem_divisors hd)⟩)
  have hcard := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have hnat : σ 0 n ≤ 2 * n.sqrt := by
    simpa [ArithmeticFunction.sigma_zero_apply, small, two_mul] using hcard
  have hsqrt : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  exact (show (σ 0 n : ℝ) ≤ 2 * (n.sqrt : ℝ) by exact_mod_cast hnat).trans (by gcongr)

private theorem tendsto_sigma_zero_div :
    Tendsto (fun p : ℕ => (σ 0 p : ℝ) / p) atTop (𝓝 0) := by
  apply squeeze_zero (fun p => by positivity)
    (fun p => div_le_div_of_nonneg_right (sigma_zero_le_two_sqrt p) (Nat.cast_nonneg _))
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [mul_div_assoc, Real.sqrt_div_self, mul_zero, Pi.inv_apply, Function.comp_apply]
    using hroot.inv_tendsto_atTop.const_mul 2

private theorem summable_tail_terms (k p : ℕ) : Summable (sigmaTailTerm k p) := by
  have hs := ((summable_nat_add_iff p).mpr (summable_sigma_div_factorial k)).mul_left
    ((p - 1)! : ℝ)
  refine hs.congr fun j => ?_
  dsimp [sigmaTailTerm]
  rw [Nat.add_comm p j]
  ring

private theorem sigma_le_card_mul {k : ℕ} (hk : k ≤ 1) (n : ℕ) : σ k n ≤ σ 0 n * n := by
  refine (ArithmeticFunction.sigma_mono k 1 n hk).trans ?_
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_zero_apply]
  simpa using (sum_le_sum (s := n.divisors) fun d hd => Nat.divisor_le hd)

private theorem low_tail_remainder {k p : ℕ} (hk : k ≤ 1) (hp : 2 ≤ p) :
    0 ≤ (∑' j, sigmaTailTerm k p j) - (σ k p : ℝ) / p ∧
    (∑' j, sigmaTailTerm k p j) - (σ k p : ℝ) / p ≤
      2 * ((σ 0 (p + 1) : ℝ) / (p + 1 : ℕ)) + 7 / ((p : ℝ) - 1) := by
  have hp0 : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hf : ((p - 1)! : ℝ) ≠ 0 := by positivity
  have hfac : (p ! : ℝ) = (p : ℝ) * (p - 1)! := by
    exact_mod_cast (Nat.mul_factorial_pred hp0.ne').symm
  have term0 : sigmaTailTerm k p 0 = (σ k p : ℝ) / p := by
    simp only [sigmaTailTerm, Nat.add_zero, hfac]
    field_simp
  have term1 : sigmaTailTerm k p 1 ≤ 2 * ((σ 0 (p + 1) : ℝ) / (p + 1 : ℕ)) := by
    have hs : (σ k (p + 1) : ℝ) ≤ (σ 0 (p + 1) : ℝ) * (p + 1 : ℕ) := by
      exact_mod_cast sigma_le_card_mul hk (p + 1)
    have hp1 : ((p + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
      exact_mod_cast (show p + 1 ≤ 2 * p by omega)
    have hnum := hs.trans (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _))
    simp only [sigmaTailTerm, Nat.factorial_succ, Nat.cast_mul, hfac]
    field_simp
    linarith only [hnum]
  let rest (r : ℕ) := ∑' i, sigmaTailTerm r p (i + 2)
  have split (r : ℕ) : sigmaTailTerm r p 0 + sigmaTailTerm r p 1 + rest r =
      ∑' j, sigmaTailTerm r p j := by
    simpa [rest, sum_range_succ] using (summable_tail_terms r p).sum_add_tsum_nat_add 2
  have hmono : rest k ≤ rest 2 := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 2).mpr (summable_tail_terms k p))
      ((summable_nat_add_iff 2).mpr (summable_tail_terms 2 p))
    intro i
    unfold sigmaTailTerm
    gcongr
    exact ArithmeticFunction.sigma_mono _ _ _ (by omega)
  have htwo := (sigma_tail_sub_prefix_bounds (k := 2) le_rfl hp).2
  rw [← split 2] at htwo
  simp only [sigmaTailPrefix, sum_range_succ, sum_range_zero, zero_add] at htwo
  have hn : 0 ≤ rest k := tsum_nonneg fun i => by unfold sigmaTailTerm; positivity
  have h1 : 0 ≤ sigmaTailTerm k p 1 := by unfold sigmaTailTerm; positivity
  rw [← split k, term0]
  constructor
  · linarith
  · linarith

private theorem tendsto_low_tail_sub_first {k : ℕ} (hk : k ≤ 1) :
    Tendsto (fun p : ℕ => (∑' j, sigmaTailTerm k p j) - (σ k p : ℝ) / p) atTop (𝓝 0) := by
  apply squeeze_zero' ((eventually_ge_atTop 2).mono fun _ hp => (low_tail_remainder hk hp).1)
    ((eventually_ge_atTop 2).mono fun _ hp => (low_tail_remainder hk hp).2)
  have hden : Tendsto (fun p : ℕ => (p : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  simpa using ((tendsto_sigma_zero_div.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
    (hden.const_div_atTop 7)

/-- The entire scaled `σ₀` tail tends to zero along all natural cutoffs. -/
theorem tendsto_sigma_zero_tail :
    Tendsto (fun p : ℕ => ∑' j, sigmaTailTerm 0 p j) atTop (𝓝 0) := by
  simpa using (tendsto_low_tail_sub_first (k := 0) (by decide)).add tendsto_sigma_zero_div

/-- The first term approximates the scaled `σ₁` tail along all natural cutoffs. -/
theorem tendsto_sigma_one_tail_sub_first :
    Tendsto (fun p : ℕ => (∑' j, sigmaTailTerm 1 p j) - (σ 1 p : ℝ) / p) atTop (𝓝 0) :=
  tendsto_low_tail_sub_first le_rfl

/-- Along `d*q` with `d` fixed and `q` tending to infinity through primes, the scaled
`σ₁` tail tends to the abundancy ratio `σ₁(d)/d`. -/
theorem tendsto_sigma_one_tail_prime_mul {ι : Type*} {l : Filter ι} {q : ι → ℕ}
    {d : ℕ} (hd : 0 < d) (hq : Tendsto q l atTop) (hprime : ∀ᶠ i in l, (q i).Prime) :
    Tendsto (fun i => ∑' j, sigmaTailTerm 1 (d * q i) j) l (𝓝 ((σ 1 d : ℝ) / d)) := by
  have hcut : Tendsto (fun i => d * q i) l atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hd) hq
  have hmain : Tendsto (fun i => (σ 1 (d * q i) : ℝ) / (d * q i : ℕ)) l
      (𝓝 ((σ 1 d : ℝ) / d)) := by
    have hinv := (tendsto_natCast_atTop_atTop.comp hq).const_div_atTop (1 : ℝ)
    have hlim := ((hinv.const_add 1).const_mul ((σ 1 d : ℝ) / d))
    apply (by simpa using hlim : Tendsto _ l (𝓝 ((σ 1 d : ℝ) / d))).congr'
    filter_upwards [hprime, hq.eventually_gt_atTop d] with i hi hlarge
    have hc := (hi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlarge)).symm
    have hσ : σ 1 (q i) = 1 + q i := by
      rw [ArithmeticFunction.sigma_one_apply, hi.divisors, sum_pair hi.one_lt.ne]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hσ]
    push_cast
    have hq0 : (q i : ℝ) ≠ 0 := by exact_mod_cast hi.ne_zero
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  simpa using (tendsto_sigma_one_tail_sub_first.comp hcut).add hmain

end ErdosSwarm.Erdos252
