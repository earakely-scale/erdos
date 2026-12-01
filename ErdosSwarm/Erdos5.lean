import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.Primorial
import FormalConjecturesForMathlib.NumberTheory.PrimeGap

/-!
# Erdős Problem 5: elementary bounds on the primes

`nth_prime_le`: Chebyshev's lower bound on `π` gives `p_N ≤ C · N · log N` eventually.
-/

open Real Filter

namespace ErdosSwarm.Erdos5

/-- `π (p_N) = N + 1` (with `nth` 0-indexed, `p_0 = 2`). -/
theorem primeCounting_nth_prime (N : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime N) = N + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
    ← Nat.primeCounting', Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime N)]

/-- A run of `L` nonprimes immediately after `m ≥ 3` lies in a prime gap exceeding `L`. -/
theorem primeGap_of_composite_run {m L : ℕ} (hm : 3 ≤ m)
    (h : ∀ i ∈ Finset.Icc 1 L, ¬ (m + i).Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ n.nth Nat.Prime ≤ m ∧
      m + L < (n + 1).nth Nat.Prime ∧ L < primeGap n := by
  let k := Nat.count Nat.Prime (m + 1)
  have hk : 1 < k :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (by
      rw [Nat.nth_prime_one_eq_three]
      omega)
  let n := k - 1
  have hn : n + 1 = k := by omega
  have hprev : n.nth Nat.Prime ≤ m := by
    have hlt : n.nth Nat.Prime < m + 1 := Nat.nth_lt_of_lt_count (show n < k by omega)
    omega
  have hnext : m + 1 ≤ (n + 1).nth Nat.Prime := by
    rw [hn]
    exact Nat.le_nth_count Nat.infinite_setOfPred_prime _
  have hend : m + L < (n + 1).nth Nat.Prime := by
    by_contra! hle
    let i := (n + 1).nth Nat.Prime - m
    have hi : i ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : m + i = (n + 1).nth Nat.Prime := by omega
    exact h i hi (heq ▸ Nat.prime_nth_prime (n + 1))
  refine ⟨n, by omega, hprev, hend, ?_⟩
  unfold primeGap
  omega

/-- The `N`-th prime is at most `C · N · log N` for large `N`. -/
theorem nth_prime_le : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (Nat.nth Nat.Prime N : ℝ) ≤ C * N * Real.log N := by
  refine ⟨36, ?_⟩
  have hlog : ∀ᶠ x : ℝ in atTop, log x ≤ (log 2 / 4) * x := by
    have := isLittleO_log_id_atTop.bound (c := log 2 / 4) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    simpa [abs_of_nonneg (log_nonneg hx1), abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] using hx
  have htend : Tendsto (fun N : ℕ => ((Nat.nth Nat.Prime N : ℕ) : ℝ) + 1) atTop atTop := by
    have h1 : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    exact tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp h1)
  filter_upwards [htend.eventually hlog, eventually_ge_atTop 4] with N hN hN4
  have hp2 : 2 ≤ Nat.nth Nat.Prime N := (Nat.prime_nth_prime N).two_le
  have hpi := Chebyshev.pi_ge (Nat.nth Nat.Prime N)
  rw [primeCounting_nth_prime] at hpi
  set p := Nat.nth Nat.Prime N
  have hp : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hN4' : (4:ℝ) ≤ N := by exact_mod_cast hN4
  have hlogp : 0 < log (p:ℝ) := log_pos (by linarith)
  have hl2 : 0.6931471803 < log 2 := Real.log_two_gt_d9
  push_cast at hpi hN
  rw [div_le_iff₀ hlogp] at hpi
  -- `p · log 2 / 2 ≤ (N + 1) · log p`
  have hA : (p:ℝ) * log 2 ≤ 2 * ((N + 1) * log p) := by nlinarith
  -- `log p ≤ 2 √p`, so `√p ≤ 6 (N + 1)`
  have hsq := log_le_rpow_div (x := (p:ℝ)) (by positivity) (one_half_pos)
  rw [← sqrt_eq_rpow] at hsq
  have hs : sqrt (p:ℝ) ^ 2 = p := sq_sqrt (by positivity)
  have hs0 : 0 < sqrt (p:ℝ) := sqrt_pos.2 (by linarith)
  have hs6 : sqrt (p:ℝ) ≤ 6 * (N + 1) := by
    have : sqrt (p:ℝ) * sqrt (p:ℝ) * log 2 ≤ 4 * (N + 1) * sqrt (p:ℝ) := by nlinarith
    nlinarith
  -- `p ≤ 64 N ^ 4`, so `log p ≤ 6 log 2 + 4 log N ≤ 7 log N`
  have hp64 : (p:ℝ) ≤ 2 ^ 6 * (N:ℝ) ^ 4 := by
    have h1 : (N:ℝ) + 1 ≤ (N:ℝ) ^ 2 := by nlinarith
    have h2 : (p:ℝ) ≤ 36 * ((N:ℝ) + 1) ^ 2 := by rw [← hs]; nlinarith
    have h3 : ((N:ℝ) + 1) ^ 2 ≤ (N:ℝ) ^ 4 := by
      calc ((N:ℝ) + 1) ^ 2 ≤ ((N:ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (N:ℝ) ^ 4 := by ring
    nlinarith
  have hlogN : 2 * log 2 ≤ log (N:ℝ) := by
    rw [← log_rpow (by norm_num)]; exact log_le_log (by norm_num) (by norm_num; linarith)
  have hlp : log (p:ℝ) ≤ 7 * log (N:ℝ) := by
    have := log_le_log (by linarith) hp64
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at this
    push_cast at this
    linarith
  nlinarith

open Finset in
theorem exists_primorial_totient_le {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ((primorial z).totient : ℝ) ≤ ε * primorial z := by
  have hns := not_summable_one_div_on_primes
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) n := fun n =>
    Set.indicator_nonneg (fun p _ => by positivity) n
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 hns
  have hev := ht.eventually_ge_atTop (-Real.log ε)
  obtain ⟨z, hz⟩ := hev.exists
  have hsum : ∑ i ∈ range z, Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i
      = ∑ p ∈ (range z).filter Nat.Prime, (1 : ℝ) / p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.Prime <;> simp [Set.indicator, h]
  rw [hsum] at hz
  refine ⟨z, ?_⟩
  have hsub : (range z).filter Nat.Prime ⊆ (primorial z).primeFactors := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [primeFactors_primorial]
    show p ∈ (range (z + 1)).filter Nat.Prime
    rw [mem_filter, mem_range]
    exact ⟨by omega, hp.2⟩
  have hq := Nat.totient_eq_mul_prod_factors (primorial z)
  have hR : ((primorial z).totient : ℝ) = (primorial z : ℝ) *
      ∏ p ∈ (primorial z).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa using this
  rw [hR, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∏ p ∈ (primorial z).primeFactors, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ (primorial z).primeFactors, Real.exp (-(p : ℝ)⁻¹) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have := (Nat.prime_of_mem_primeFactors hp).two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
      linarith
  refine h1.trans ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have h2 : ∑ p ∈ (range z).filter Nat.Prime, (1 : ℝ) / p ≤ ∑ p ∈ (primorial z).primeFactors, (p : ℝ)⁻¹ := by
    simp only [one_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  calc Real.exp (-∑ p ∈ (primorial z).primeFactors, (p : ℝ)⁻¹)
      ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
    _ = ε := Real.exp_log hε

open Finset in
theorem exists_shift_few_coprime {P : ℕ} (hP : 0 < P) (S : Finset ℕ) :
    ∃ m₀ < P, ((S.filter fun n => Nat.Coprime (m₀ + n) P).card : ℝ) * P ≤ P.totient * S.card := by
  have hco : ∀ m : ℕ, Nat.Coprime (m % P) P ↔ Nat.Coprime P m := by
    intro m
    simp only [Nat.Coprime]
    rw [← Nat.gcd_rec P m]
  have hcard : ∀ n : ℕ, ((range P).filter fun m₀ => Nat.Coprime (m₀ + n) P).card = P.totient := by
    intro n
    rw [Nat.totient]
    refine Finset.card_nbij (fun m => (m + n) % P) ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_range, mem_coe] at hm ⊢
      refine ⟨Nat.mod_lt _ hP, ?_⟩
      rw [Nat.coprime_comm, hco]; exact hm.2.symm
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      have := Nat.ModEq.add_right_cancel' n hab
      exact (Nat.ModEq.eq_of_lt_of_lt this ha.1 hb.1)
    · intro b hb
      simp only [mem_coe, mem_filter, mem_range] at hb
      have key : b + (P - n % P) + n = b + P * (n / P + 1) := by
        have := Nat.div_add_mod n P
        have := Nat.mod_lt n hP
        rw [Nat.mul_add]; omega
      have hmod : ((b + (P - n % P)) % P + n) % P = b := by
        rw [Nat.mod_add_mod, key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb.1]
      refine ⟨(b + (P - n % P)) % P, ?_, hmod⟩
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hP, ?_⟩
      have h3 := hb.2
      rw [← hmod, Nat.coprime_comm, hco] at h3
      exact h3.symm
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hsum : ∑ m₀ ∈ range P, (S.filter fun n => Nat.Coprime (m₀ + n) P).card
      = ∑ n ∈ S, ((range P).filter fun m₀ => Nat.Coprime (m₀ + n) P).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  simp only [hcard, Finset.sum_const, smul_eq_mul] at hsum
  have hne : (range P).Nonempty := ⟨0, by simp [hP]⟩
  have hlt : ∑ m₀ ∈ range P, (P.totient : ℝ) * S.card <
      ∑ m₀ ∈ range P, ((S.filter fun n => Nat.Coprime (m₀ + n) P).card : ℝ) * P :=
    Finset.sum_lt_sum_of_nonempty hne (fun m₀ hm => hcon m₀ (mem_range.1 hm))
  have hs' : (∑ m₀ ∈ range P, ((S.filter fun n => Nat.Coprime (m₀ + n) P).card : ℝ))
      = S.card * P.totient := by exact_mod_cast hsum
  rw [← Finset.sum_mul (f := fun m₀ => ((S.filter fun n => Nat.Coprime (m₀ + n) P).card : ℝ)), hs'] at hlt
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  nlinarith

end ErdosSwarm.Erdos5
