import FormalConjectures.ErdosProblems.«5»
import ErdosSwarm.Erdos5
import ErdosSwarm.Erdos5Lower

/-!
# Erdős Problem 5: changing the prime-gap normalization

Chebyshev's bounds squeeze the ratio of the two logarithms to one. Consequently
the two normalized gap sequences have the same finite subsequential limits.
-/

open Filter Real Topology

namespace ErdosSwarm.Erdos5

private theorem tendsto_log_bound_div_log (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => log (c * n * log n) / log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => log c / log (n : ℝ)) atTop (𝓝 0) :=
    Tendsto.div_atTop (a := log c) (by simp) hlog
  have hsmall : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto (f := log) (g := id)
      (fun x hx => by simp [show x = 0 from hx])).1 isLittleO_log_id_atTop
  have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add (hconst.add (hsmall.comp hlog))
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hl := log_pos hn'
  change 1 + (log c / log n + log (log n) / log n) = log (c * n * log n) / log n
  rw [log_mul (mul_ne_zero hc.ne' hn0.ne') hl.ne', log_mul hc.ne' hn0.ne']
  field_simp
  ring

/-- The logarithm of the indexed prime is asymptotic to the logarithm of its index. -/
theorem tendsto_log_nth_prime_div_log :
    Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨c, hc, hlo⟩ := le_nth_prime
  obtain ⟨C, hhi⟩ := nth_prime_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_log_bound_div_log c hc)
    (tendsto_log_bound_div_log (max C 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) ?_ ?_
  · filter_upwards [hlo, eventually_gt_atTop (1 : ℕ)] with n hn hn1
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
    have hl := log_pos hn'
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) hn) hl.le
  · filter_upwards [hhi, eventually_gt_atTop (1 : ℕ)] with n hn hn1
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn1
    have hl := log_pos hn'
    have hp : (0 : ℝ) < Nat.nth Nat.Prime n := by
      exact_mod_cast (Nat.prime_nth_prime n).pos
    have hbound : (Nat.nth Nat.Prime n : ℝ) ≤ max C 1 * n * log n :=
      hn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hl.le)
    exact div_le_div_of_nonneg_right (log_le_log hp hbound) hl.le

/-- The consecutive prime gap normalized by the logarithm of the smaller prime. -/
noncomputable def primeNormalizedGap (n : ℕ) : ℝ :=
  (primeGap n : ℝ) / log (Nat.nth Nat.Prime n : ℝ)

/-- Both normalizations give the same finite limit along any strictly increasing subsequence. -/
theorem tendsto_primeNormalizedGap_iff {s : ℕ → ℕ} (hs : StrictMono s) {x : ℝ} :
    Tendsto (fun i => primeNormalizedGap (s i)) atTop (𝓝 x) ↔
      Tendsto (fun i => _root_.Erdos5.normalizedGap (s i)) atTop (𝓝 x) := by
  have hratio := tendsto_log_nth_prime_div_log.comp hs.tendsto_atTop
  have hlogs : ∀ᶠ i : ℕ in atTop, 0 < log (s i : ℝ) :=
    (hs.tendsto_atTop.eventually (eventually_gt_atTop (1 : ℕ))).mono fun i hi =>
      log_pos (by exact_mod_cast hi)
  constructor
  · intro h
    have hm := h.mul hratio
    rw [mul_one] at hm
    refine hm.congr' ?_
    refine Eventually.of_forall fun i => ?_
    have hp : (1 : ℝ) < Nat.nth Nat.Prime (s i) := by
      exact_mod_cast (Nat.prime_nth_prime (s i)).one_lt
    change (primeGap (s i) : ℝ) / log (Nat.nth Nat.Prime (s i) : ℝ) *
      (log (Nat.nth Nat.Prime (s i) : ℝ) / log (s i : ℝ)) =
        (primeGap (s i) : ℝ) / log (s i : ℝ)
    rw [div_mul_div_comm, mul_comm (log (Nat.nth Nat.Prime (s i) : ℝ)),
      mul_div_mul_right _ _ (log_pos hp).ne']
  · intro h
    have hd := h.div hratio one_ne_zero
    rw [div_one] at hd
    refine hd.congr' ?_
    filter_upwards [hlogs] with i hi
    change ((primeGap (s i) : ℝ) / log (s i : ℝ)) /
      (log (Nat.nth Nat.Prime (s i) : ℝ) / log (s i : ℝ)) = primeNormalizedGap (s i)
    rw [primeNormalizedGap, div_div_div_cancel_right₀ hi.ne']

/-- The finite cluster set for the prime-log normalization equals the Formal Conjectures set. -/
theorem primeNormalizedGap_limitPointSet :
    {x : ℝ | MapClusterPt x atTop primeNormalizedGap} = _root_.Erdos5.limitPointSet := by
  ext x
  rw [_root_.Erdos5.mem_limitPointSet_iff]
  change MapClusterPt x atTop primeNormalizedGap ↔ _
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := h.tendsto_subseq
    exact ⟨s, hs, (tendsto_primeNormalizedGap_iff hs).1 ht⟩
  · rintro ⟨s, hs, ht⟩
    exact ((tendsto_primeNormalizedGap_iff hs).2 ht).mapClusterPt.of_comp hs.tendsto_atTop

end ErdosSwarm.Erdos5
