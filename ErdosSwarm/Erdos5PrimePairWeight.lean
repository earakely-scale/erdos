import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Averaging the prime-pair weight over a shifted interval

For the pair of prime candidates `n, n + h`, each odd prime `p` dividing the shift
contributes the factor `(p - 1) / (p - 2)` to the sieve weight. We bound their product
by three times the sum of the reciprocal divisors of `h`. The sum of these weights over
`H < h ≤ H + L` is at most `6L + 3(1 + log(H + L))`. The error depends logarithmically on the
right endpoint, so the estimate applies to windows of length proportional to `log X`
at shifts of that order. This supplies the weight estimate for the arithmetic input to
the conditional Erdős–Ricci theorem in `Erdos5SieveRicci`.
-/

open Finset

namespace ErdosSwarm.Erdos5

/-- The product of the odd-prime correction factors for a prime pair of separation `h`.
At `h = 0`, `Nat.primeFactors 0` is empty and the product equals one. -/
noncomputable def primePairWeight (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / (p - 2)

private noncomputable def correction (n : ℕ) : ℝ :=
  (n : ℝ) * (n - 1) / ((n - 2) * (n + 1))

private theorem one_le_correction {n : ℕ} (hn : 2 < n) : 1 ≤ correction n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  unfold correction
  apply (le_div_iff₀ (mul_pos (by linarith) (by positivity))).2
  nlinarith

/-- Over all integers from three to `N` the correction factors telescope. -/
private theorem prod_correction (N : ℕ) (hN : 2 ≤ N) :
    ∏ n ∈ Ioc 2 N, correction n = 3 * ((N : ℝ) - 1) / (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn, ih]
    unfold correction
    push_cast
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp (disch := linarith)
    ring

private theorem prod_one_add_inv_le_divisors {h : ℕ} (hh : 0 < h)
    {s : Finset ℕ} (hs : s ⊆ h.primeFactors) :
    ∏ p ∈ s, (1 + (p : ℝ)⁻¹) ≤ ∑ d ∈ h.divisors, (d : ℝ)⁻¹ := by
  let f (t : Finset ℕ) := ∏ p ∈ t, p
  have hprimes {t : Finset ℕ} (ht : t ∈ s.powerset) :
      (f t).primeFactors = t :=
    Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (hs ((mem_powerset.mp ht) hp))
  have hinj : Set.InjOn f (s.powerset : Set (Finset ℕ)) := by
    intro t ht u hu htu
    rw [← hprimes ht, ← hprimes hu, htu]
  have hdiv : s.powerset.image f ⊆ h.divisors := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr
      ⟨(prod_dvd_prod_of_subset t h.primeFactors id ((mem_powerset.mp ht).trans hs)).trans
        h.prod_primeFactors_dvd, hh.ne'⟩
  rw [prod_one_add]
  calc ∑ t ∈ s.powerset, ∏ p ∈ t, (p : ℝ)⁻¹ =
        ∑ d ∈ s.powerset.image f, (d : ℝ)⁻¹ := by
          rw [sum_image hinj]
          simp only [f, Nat.cast_prod, prod_inv_distrib]
    _ ≤ ∑ d ∈ h.divisors, (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hdiv fun d _ _ => by positivity

/-- For positive shifts the prime-pair weight is bounded by three times the sum of the
reciprocals of all divisors. -/
theorem primePairWeight_le_three_mul_sum_divisors {h : ℕ} (hh : 0 < h) :
    primePairWeight h ≤ 3 * ∑ d ∈ h.divisors, (d : ℝ)⁻¹ := by
  let s := h.primeFactors.filter (2 < ·)
  let N := max 2 h
  have hN : 2 ≤ N := le_max_left _ _
  have hs : s ⊆ Ioc 2 N := by
    intro p hp
    obtain ⟨hp', h2⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨h2, (Nat.le_of_dvd hh (Nat.dvd_of_mem_primeFactors hp')).trans
      (le_max_right _ _)⟩
  have hcorr : ∏ p ∈ s, correction p ≤ 3 := by
    calc ∏ p ∈ s, correction p ≤ ∏ p ∈ Ioc 2 N, correction p :=
          prod_le_prod_of_subset_of_one_le hs
            (fun p hp => zero_le_one.trans (one_le_correction (mem_filter.mp hp).2))
            (fun p hp _ => one_le_correction (mem_Ioc.mp hp).1)
      _ = _ := prod_correction N hN
      _ ≤ 3 := by
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < N + 1)).2
        linarith
  calc primePairWeight h = ∏ p ∈ s, correction p * (1 + (p : ℝ)⁻¹) := by
          apply prod_congr rfl
          intro p hp
          have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
          unfold correction
          field_simp (disch := linarith)
    _ = (∏ p ∈ s, correction p) * ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := prod_mul_distrib
    _ ≤ 3 * ∑ d ∈ h.divisors, (d : ℝ)⁻¹ :=
      mul_le_mul hcorr (prod_one_add_inv_le_divisors hh (filter_subset _ _))
        (prod_nonneg fun _ _ => by positivity) (by norm_num)

private theorem card_multiples_Ioc_le (H L d : ℕ) :
    ((Ioc H (H + L)).filter (d ∣ ·)).card ≤ L / d + 1 := by
  have hsplit : (Ioc 0 (H + L)).filter (d ∣ ·) =
      (Ioc 0 H).filter (d ∣ ·) ∪ (Ioc H (H + L)).filter (d ∣ ·) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.le_add_right _ _)]
  have hdisj : Disjoint ((Ioc 0 H).filter (d ∣ ·)) ((Ioc H (H + L)).filter (d ∣ ·)) := by
    refine disjoint_left.mpr fun n hn hm => ?_
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hn).1).2) (mem_Ioc.mp (mem_filter.mp hm).1).1
  have hc := congrArg Finset.card hsplit
  rw [card_union_of_disjoint hdisj, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hc
  have := Nat.add_div_le_div_add_div_add_one H L d
  omega

/-- A shifted interval average of the reciprocal-divisor sum, uniform in its left endpoint. -/
theorem sum_reciprocal_divisors_Ioc_le (H L : ℕ) :
    ∑ h ∈ Ioc H (H + L), ∑ d ∈ h.divisors, (d : ℝ)⁻¹ ≤
      2 * L + (1 + Real.log (H + L)) := by
  let N := H + L
  have hsum : ∑ h ∈ Ioc H N, ∑ d ∈ h.divisors, (d : ℝ)⁻¹ =
      ∑ d ∈ Ioc 0 N, (((Ioc H N).filter (d ∣ ·)).card : ℝ) * (d : ℝ)⁻¹ := by
    calc ∑ h ∈ Ioc H N, ∑ d ∈ h.divisors, (d : ℝ)⁻¹ =
          ∑ h ∈ Ioc H N, ∑ d ∈ Ioc 0 N, if d ∣ h then (d : ℝ)⁻¹ else 0 := by
            apply sum_congr rfl
            intro h hh
            have hh0 : 0 < h := (Nat.zero_le H).trans_lt (mem_Ioc.mp hh).1
            rw [← sum_filter]
            congr 1
            ext d
            simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
            exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hh0,
              (Nat.le_of_dvd hh0 hd.1).trans (mem_Ioc.mp hh).2⟩, hd.1⟩,
              fun hd => ⟨hd.2, hh0.ne'⟩⟩
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [← sum_filter]
        simp
  have hsq : ∑ d ∈ Ioc 0 N, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
    simpa [Ioo_add_one_right_eq_Ioc] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))
  have hharm : ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹ ≤ 1 + Real.log N := by
    simpa [harmonic_eq_sum_Icc, ← Icc_add_one_left_eq_Ioc] using harmonic_le_one_add_log N
  calc ∑ h ∈ Ioc H (H + L), ∑ d ∈ h.divisors, (d : ℝ)⁻¹ =
        ∑ d ∈ Ioc 0 N, (((Ioc H N).filter (d ∣ ·)).card : ℝ) * (d : ℝ)⁻¹ := hsum
    _ ≤ ∑ d ∈ Ioc 0 N, ((L : ℝ) * ((d : ℝ) ^ 2)⁻¹ + (d : ℝ)⁻¹) := by
      refine sum_le_sum fun d _ => ?_
      have hc : (((Ioc H N).filter (d ∣ ·)).card : ℝ) ≤ (L / d : ℕ) + (1 : ℝ) := by
        exact_mod_cast card_multiples_Ioc_le H L d
      calc _ ≤ ((L : ℝ) / d + 1) * (d : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hc.trans (add_le_add Nat.cast_div_le le_rfl))
              (by positivity)
        _ = _ := by ring
    _ = (L : ℝ) * (∑ d ∈ Ioc 0 N, ((d : ℝ) ^ 2)⁻¹) + ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹ := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * L + (1 + Real.log (H + L)) := by
      rw [mul_comm (2 : ℝ), ← Nat.cast_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) hharm

/-- In any interval of positive shifts of length `L`, the total prime-pair weight is
at most `6L + 3(1 + log(H + L))`. -/
theorem sum_primePairWeight_Ioc_le (H L : ℕ) :
    ∑ h ∈ Ioc H (H + L), primePairWeight h ≤ 6 * L + 3 * (1 + Real.log (H + L)) := by
  calc ∑ h ∈ Ioc H (H + L), primePairWeight h ≤
        ∑ h ∈ Ioc H (H + L), 3 * ∑ d ∈ h.divisors, (d : ℝ)⁻¹ :=
          sum_le_sum fun _ hh => primePairWeight_le_three_mul_sum_divisors
            ((Nat.zero_le H).trans_lt (mem_Ioc.mp hh).1)
    _ = 3 * ∑ h ∈ Ioc H (H + L), ∑ d ∈ h.divisors, (d : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ 6 * L + 3 * (1 + Real.log (H + L)) := by
      linarith [sum_reciprocal_divisors_Ioc_le H L]

end ErdosSwarm.Erdos5
