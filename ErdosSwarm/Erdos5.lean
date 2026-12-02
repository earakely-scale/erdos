import Mathlib.NumberTheory.Bertrand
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

/-- Consecutive primes are strictly increasing, so their gap is positive. -/
theorem primeGap_pos (n : ℕ) : 0 < primeGap n := by
  unfold primeGap
  exact Nat.sub_pos_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n))

/-- The primes are zero-indexed, with `p_0 = 2` and `p_1 = 3`. -/
theorem primeGap_zero : primeGap 0 = 1 := by
  simp [primeGap, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

/-- The gap from the prime `3` to the next prime `5` is `2`. -/
theorem primeGap_one : primeGap 1 = 2 := by
  simp [primeGap]

/-- The gap from the prime `5` to the next prime `7` is `2`. -/
theorem primeGap_two : primeGap 2 = 2 := by
  simp [primeGap]

/-- The gap from the prime `7` to the next prime `11` is `4`. -/
theorem primeGap_three : primeGap 3 = 4 := by
  simp [primeGap]

/-- Every gap after the first is even because both endpoint primes are odd. -/
theorem primeGap_even {n : ℕ} (hn : 1 ≤ n) : Even (primeGap n) := by
  have nth_odd (k : ℕ) (hk : 0 < k) : Odd (Nat.nth Nat.Prime k) := by
    have hlt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hk
    rw [Nat.nth_prime_zero_eq_two] at hlt
    exact (Nat.prime_nth_prime k).odd_of_ne_two hlt.ne'
  obtain ⟨a, ha⟩ := nth_odd n hn
  obtain ⟨b, hb⟩ := nth_odd (n + 1) (Nat.succ_pos n)
  refine ⟨b - a, ?_⟩
  unfold primeGap
  omega

/-- Bertrand's postulate gives a factor-two bound for consecutive primes. -/
theorem nth_prime_succ_le_two_mul (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime n).ne_zero
  obtain ⟨k, rfl⟩ := Nat.subset_range_nth (show p ∈ Set.ofPred Nat.Prime from hp)
  have hnk := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt
  exact ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (Nat.succ_le_of_lt hnk)).trans hle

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

open Classical in
theorem card_smooth_le (z L : ℕ) :
    ((Finset.Icc 1 L).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)).card
      ≤ (Nat.log 2 L + 1) ^ z := by
  classical
  set S := (Finset.Icc 1 L).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)
  let T : Finset (ℕ → ℕ) := (Fintype.piFinset (fun _ : Finset.Icc 2 z => Finset.range (Nat.log 2 L + 1))).image
    (fun g => fun p => if h : p ∈ Finset.Icc 2 z then g ⟨p, h⟩ else 0)
  have hmem : ∀ n ∈ S, (fun p : ℕ => if p ∈ Finset.Icc 2 z then n.factorization p else 0) ∈ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    refine Finset.mem_image.2 ⟨fun p => n.factorization p.1, ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
      intro p
      have hp2 : 2 ≤ p.1 := (Finset.mem_Icc.1 p.2).1
      exact Nat.le_log_of_pow_le (by norm_num)
        (le_trans (Nat.pow_le_pow_left hp2 _) (le_trans (Nat.ordProj_le _ (by omega)) hn.1.2))
    · funext p
      by_cases h : p ∈ Finset.Icc 2 z <;> simp [h]
  have hfact0 : ∀ n ∈ S, ∀ p, p ∉ Finset.Icc 2 z → n.factorization p = 0 := by
    intro n hn p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    by_contra h
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h)
    have := hn.2 p hpp (Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.2 h))
    exact hp (Finset.mem_Icc.2 ⟨hpp.two_le, this⟩)
  have hinj : Set.InjOn (fun n : ℕ => fun p : ℕ => if p ∈ Finset.Icc 2 z then n.factorization p else 0) S := by
    intro a ha b hb hab
    have ha' := ha; have hb' := hb
    simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha' hb'
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p ∈ Finset.Icc 2 z
    · have := congrFun hab p
      simpa [hp] using this
    · rw [hfact0 a ha p hp, hfact0 b hb p hp]
  calc S.card ≤ T.card := Finset.card_le_card_of_injOn _ (fun n hn => hmem n hn) hinj
    _ ≤ (Fintype.piFinset (fun _ : Finset.Icc 2 z => Finset.range (Nat.log 2 L + 1))).card :=
        Finset.card_image_le
    _ = (Nat.log 2 L + 1) ^ (z + 1 - 2) := by
        simp [Fintype.card_piFinset]
    _ ≤ (Nat.log 2 L + 1) ^ z := Nat.pow_le_pow_right (by omega) (by omega)


open Classical in
theorem card_candidates_le (z K u x : ℕ) (hK : 1 ≤ K) :
    ((Finset.Icc 1 (u * x)).filter
        (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z ∨ x / K < p)).card
      ≤ (Nat.log 2 (u * x) + 1) ^ z + u * K * Nat.primeCounting (u * x) := by
  set L := u * x with hL
  set R : Finset ℕ := (Finset.range (L + 1)).filter Nat.Prime with hR
  have hRc : R.card = Nat.primeCounting L := by
    rw [hR, ← Nat.count_eq_card_filter_range]; rfl
  have hsub : ((Finset.Icc 1 L).filter
        (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z ∨ x / K < p)) ⊆
      ((Finset.Icc 1 L).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z)) ∪
      R.biUnion (fun q => (Finset.Icc 1 (u * K)).image (fun k => q * k)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases hs : ∀ p, p.Prime → p ∣ n → p ≤ z
    · exact Finset.mem_union_left _ (by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨hn.1, hs⟩)
    · push Not at hs
      obtain ⟨p, hp, hpn, hpz⟩ := hs
      have hxp : x / K < p := (hn.2 p hp hpn).resolve_left (by omega)
      obtain ⟨k, hk⟩ := hpn
      have hp0 : 0 < p := hp.pos
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hk; omega
        · exact h
      have hpL : p ≤ L := by
        have : p ≤ n := Nat.le_of_dvd (by omega) ⟨k, hk⟩
        omega
      have h1 : x < K * p := by
        have := Nat.lt_mul_div_succ x (show 0 < K by omega)
        calc x < K * (x / K + 1) := this
          _ ≤ K * p := Nat.mul_le_mul_left _ hxp
      have h2 : k ≤ u * K := by
        have h3 : k * p ≤ u * K * p := by
          calc k * p = n := by rw [hk]; ring
            _ ≤ u * x := hn.1.2
            _ ≤ u * (K * p) := Nat.mul_le_mul_left _ h1.le
            _ = u * K * p := by ring
        exact Nat.le_of_mul_le_mul_right h3 hp0
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, ?_, ?_⟩)
      · simp [hR, hp, hpL]
      · exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk1, h2⟩, hk.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
        gcongr
        · exact card_smooth_le z L
        · calc _ ≤ ∑ q ∈ R, ((Finset.Icc 1 (u * K)).image (fun k => q * k)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ q ∈ R, (u * K) := Finset.sum_le_sum fun q _ => by
                refine Finset.card_image_le.trans ?_; simp
            _ = u * K * Nat.primeCounting L := by
                rw [Finset.sum_const, hRc, smul_eq_mul, mul_comm]


open Classical in
theorem eventually_card_primes_Ioc : ∀ᶠ x : ℕ in Filter.atTop,
    (x : ℝ) / (4 * Real.log x) ≤ ((Finset.Ioc (x / 4) x).filter Nat.Prime).card := by
  -- error terms are eventually small
  have hlog : ∀ᶠ y : ℝ in atTop, Real.log y ≤ (1 / 100) * y ^ (1 / 2 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (show (0 : ℝ) < 1 / 100 by norm_num)
    filter_upwards [this, eventually_gt_atTop (1 : ℝ)] with y hy hy1
    have hy0 : 0 < y := by linarith
    simpa [Real.norm_eq_abs, abs_of_pos (Real.log_pos hy1), abs_of_pos (Real.rpow_pos_of_pos hy0 _)] using hy
  have hlogN : ∀ᶠ x : ℕ in atTop, Real.log x ≤ (1 / 100) * (x : ℝ) ^ (1 / 2 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hlog
  filter_upwards [hlogN, eventually_ge_atTop 4] with x hx hx4
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx4
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  set c := ((Finset.Ioc (x / 4) x).filter Nat.Prime).card with hc
  have hsq : (x : ℝ) ^ (1 / 2 : ℝ) = √x := by rw [Real.sqrt_eq_rpow]
  rw [hsq] at hx
  have hsqx : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt hx0.le
  have hsq1 : 1 ≤ √(x : ℝ) := by rw [Real.one_le_sqrt]; linarith
  -- theta difference
  have hdiff : Chebyshev.theta (x : ℝ) - Chebyshev.theta ((x / 4 : ℕ) : ℝ) ≤ c * Real.log x := by
    have hsplit : Chebyshev.theta (x : ℝ) = Chebyshev.theta ((x / 4 : ℕ) : ℝ) +
        ∑ p ∈ (Finset.Ioc (x / 4) x).filter Nat.Prime, Real.log p := by
      simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
      rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _)]
    rw [hsplit, add_sub_cancel_left]
    calc _ ≤ ∑ p ∈ (Finset.Ioc (x / 4) x).filter Nat.Prime, Real.log x :=
          Finset.sum_le_sum fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
            exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
      _ = c * Real.log x := by simp [hc]
  have hlow := Chebyshev.theta_ge x
  have hup : Chebyshev.theta ((x / 4 : ℕ) : ℝ) ≤ Real.log 4 * ((x : ℝ) / 4) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_div_le) (Real.log_nonneg (by norm_num)))
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl1 : Real.log ((x : ℝ) + 1) ≤ 3 * Real.log x := by
    have h2 : (4 : ℝ) * x ≤ (x : ℝ) ^ 2 := by nlinarith
    have h3 : (x : ℝ) + 1 ≤ (x : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h2 hx0.le]
    calc Real.log ((x : ℝ) + 1) ≤ Real.log ((x : ℝ) ^ 3) := Real.log_le_log (by positivity) h3
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hs1 : Real.log x * √(x : ℝ) ≤ x / 100 := by nlinarith
  have hs2 : Real.log x ≤ x / 100 := by
    have : √(x : ℝ) ≤ x := by nlinarith
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end ErdosSwarm.Erdos5
