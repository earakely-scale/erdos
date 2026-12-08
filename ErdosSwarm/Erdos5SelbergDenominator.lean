import ErdosSwarm.Erdos5LocalRoots
import ErdosSwarm.Erdos5PrimePairWeight
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# A lower bound for the prime-pair Selberg denominator

For odd primes up to `R`, give a prime `p` the weight `ρ / (p - ρ)`, where
`ρ = rootCount h p` counts the roots of `x (x + h)` modulo `p`. The Euler product
over these primes dominates the square of the harmonic sum, up to the factor
`4 * primePairWeight h`. With subsets weighted by the products of their prime weights,
the mean logarithm of their product is at most `4 * log R`. Consequently at least
half the mass comes from divisors at most `R ^ 8`.

The local root counts and shift correction come from `Erdos5LocalRoots` and
`Erdos5PrimePairWeight`. We use Mathlib's finite Euler product for smooth numbers.
-/

open Finset

namespace ErdosSwarm.Erdos5

/-- The odd primes included in the sieve at cutoff `R`. -/
def sieveOddPrimes (R : ℕ) : Finset ℕ := R.primesLE.filter (2 < ·)

/-- The squarefree modulus formed by the sieving primes. -/
def primePairSieveModulus (R : ℕ) : ℕ := ∏ p ∈ sieveOddPrimes R, p

/-- The Selberg factor of an odd prime for the shift `h`. -/
noncomputable def primePairSelbergFactor (h p : ℕ) : ℝ :=
  (rootCount h p : ℝ) / (p - (rootCount h p : ℝ))

/-- The sum of multiplicative Selberg factors on divisors up to `z`. -/
noncomputable def primePairSelbergDenom (h R z : ℕ) : ℝ :=
  ∑ d ∈ (primePairSieveModulus R).divisors with d ≤ z,
    ∏ p ∈ d.primeFactors, primePairSelbergFactor h p

private theorem mem_sieveOddPrimes {p R : ℕ} :
    p ∈ sieveOddPrimes R ↔ (p ≤ R ∧ p.Prime) ∧ 2 < p := by
  simp [sieveOddPrimes, Nat.mem_primesLE]

private theorem factor_nonneg {h p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    0 ≤ primePairSelbergFactor h p := by
  have h2' : (2 : ℝ) < p := by exact_mod_cast h2
  rw [primePairSelbergFactor, rootCount_prime hp]
  split_ifs <;> push_cast <;> exact div_nonneg (by norm_num) (by linarith)

/-- The finite Euler product for smooth numbers includes the reciprocals of all
positive integers up to `R`. -/
private theorem log_le_primeProduct (R : ℕ) :
    Real.log (R + 1) ≤ ∏ p ∈ R.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by simp [mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (R + 1)).2
  let I := Icc 1 R
  let e : I ↪ (R + 1).smoothNumbers :=
    ⟨fun n => ⟨n.1, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.2).1
        (Nat.lt_succ_of_le (mem_Icc.mp n.2).2)⟩,
      fun _ _ he => Subtype.ext (congrArg (fun m : (R + 1).smoothNumbers => m.val) he)⟩
  have h := hsum.summable.sum_le_tsum (I.attach.map e) (fun _ _ => by
    change 0 ≤ (_ : ℝ)⁻¹
    positivity)
  rw [hsum.tsum_eq, sum_map] at h
  change (∑ n ∈ I.attach, (n.1 : ℝ)⁻¹) ≤ _ at h
  rw [sum_attach I (fun n => (n : ℝ)⁻¹)] at h
  exact (by simpa [harmonic_eq_sum_Icc, I] using log_add_one_le_harmonic R :
    Real.log (R + 1) ≤ ∑ n ∈ I, (n : ℝ)⁻¹).trans h

/-- Counting the multiples of each prime in `(0,R]` bounds the logarithmic moment. -/
private theorem sum_log_div_prime_le {R : ℕ} (hR : 0 < R) (s : Finset ℕ)
    (hs : s ⊆ R.primesLE) : ∑ p ∈ s, Real.log p / p ≤ 2 * Real.log R := by
  have hcount : ∑ p ∈ s, (↑(R / p) : ℝ) * Real.log p =
      ∑ n ∈ Ioc 0 R, ∑ p ∈ s with p ∣ n, Real.log p := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter]
    simp [Nat.Ioc_filter_dvd_card_eq_div]
  have hlog {n : ℕ} (hn : n ∈ Ioc 0 R) :
      ∑ p ∈ s with p ∣ n, Real.log p ≤ Real.log R := by
    have hn0 := (mem_Ioc.mp hn).1
    let t := s.filter (· ∣ n)
    have ht : t ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp (hs hp)).2, hd, hn0.ne'⟩
    have hd := (prod_dvd_prod_of_subset t n.primeFactors id ht).trans n.prod_primeFactors_dvd
    have hpos : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (ht hp)).pos
    have hlt := (Nat.le_of_dvd hn0 hd).trans (mem_Ioc.mp hn).2
    have h := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < (∏ p ∈ t, p : ℕ))
      (by exact_mod_cast hlt : (∏ p ∈ t, p : ℕ) ≤ (R : ℝ))
    rwa [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero] at h
  have htotal : ∑ p ∈ s, (↑(R / p) : ℝ) * Real.log p ≤ R * Real.log R := by
    rw [hcount]
    simpa using sum_le_sum (s := Ioc 0 R) (fun n hn => hlog hn)
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  apply le_of_mul_le_mul_left (a := (R : ℝ)) _ hR'
  calc (R : ℝ) * (∑ p ∈ s, Real.log p / p) ≤
      2 * ∑ p ∈ s, (↑(R / p) : ℝ) * Real.log p := by
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro p hp
        obtain ⟨hpR, hprime⟩ := Nat.mem_primesLE.mp (hs hp)
        have hq : 1 ≤ R / p := Nat.div_pos hpR hprime.pos
        have hsmall : p ≤ p * (R / p) := by simpa using Nat.mul_le_mul_left p hq
        have htwice : R ≤ 2 * (p * (R / p)) := by
          have := Nat.div_add_mod R p
          have := Nat.mod_lt R hprime.pos
          omega
        have hdiv : (R : ℝ) / p ≤ 2 * (R / p : ℕ) := by
          apply (div_le_iff₀ (by exact_mod_cast hprime.pos : (0 : ℝ) < p)).2
          norm_cast
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using htwice
        have := mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (by exact_mod_cast hprime.one_le : (1 : ℝ) ≤ p))
        simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
    _ ≤ R * (2 * Real.log R) := by linarith

/-- The logarithmic moment of a product weight on finite subsets, evaluated by adding
one prime at a time. The identity `g = (1+g) q` makes `q` the inclusion probability. -/
private theorem subset_moment (s : Finset ℕ) (g q f : ℕ → ℝ)
    (hg : ∀ p ∈ s, g p = (1 + g p) * q p) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, g p) * (∑ p ∈ t, f p) =
      (∏ p ∈ s, (1 + g p)) * ∑ p ∈ s, q p * f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hnew :
        ∑ t ∈ s.powerset, (∏ p ∈ insert a t, g p) * (∑ p ∈ insert a t, f p) =
          (g a * f a) * (∏ p ∈ s, (1 + g p)) +
            g a * ∑ t ∈ s.powerset, (∏ p ∈ t, g p) * ∑ p ∈ t, f p := by
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hat := notMem_mono (mem_powerset.mp ht) ha
      rw [prod_insert hat, sum_insert hat]
      ring
    rw [sum_powerset_insert ha, hnew, ih (fun p hp => hg p (mem_insert_of_mem hp)),
      prod_insert ha, sum_insert ha]
    linear_combination (f a * ∏ p ∈ s, (1 + g p)) * hg a (mem_insert_self a s)

private theorem eulerProduct_le_weight {h R : ℕ} (hh : 0 < h) (hR : 2 ≤ R) :
    Real.log (R + 1) ^ 2 ≤ 4 * primePairWeight h *
      ∏ p ∈ sieveOddPrimes R, (1 + primePairSelbergFactor h p) := by
  let s := sieveOddPrimes R
  let u (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹
  let c (p : ℕ) : ℝ := ((p : ℝ) - 1) / (p - 2)
  have hu2 : u 2 = 2 := by norm_num [u]
  have hs : R.primesLE.erase 2 = s := by
    ext p
    simp only [s, mem_erase, Nat.mem_primesLE, mem_sieveOddPrimes]
    constructor
    · rintro ⟨hne, hle, hp⟩
      exact ⟨⟨hle, hp⟩, lt_of_le_of_ne hp.two_le (Ne.symm hne)⟩
    · rintro ⟨hmem, hlt⟩
      exact ⟨hlt.ne', hmem⟩
  have hlog : Real.log (R + 1) ≤ 2 * ∏ p ∈ s, u p := by
    have h := log_le_primeProduct R
    change _ ≤ ∏ p ∈ R.primesLE, u p at h
    rwa [← prod_erase_mul R.primesLE u (Nat.mem_primesLE.mpr ⟨hR, Nat.prime_two⟩),
      hs, hu2, mul_comm] at h
  have hc {p : ℕ} (hp : 2 < p) : 1 ≤ c p := by
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < p - 2)).2
    linarith
  have hw : ∏ p ∈ s, (if p ∣ h then c p else 1) ≤ primePairWeight h := by
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le (t := h.primeFactors.filter (2 < ·))
    · intro p hp
      obtain ⟨hps, hph⟩ := mem_filter.mp hp
      obtain ⟨⟨_, hprime⟩, h2⟩ := mem_sieveOddPrimes.mp hps
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hph, hh.ne'⟩, h2⟩
    · exact fun p hp => zero_le_one.trans (hc (mem_sieveOddPrimes.mp (mem_filter.mp hp).1).2)
    · exact fun p hp _ => hc (mem_filter.mp hp).2
  have hfactor (p : ℕ) (hp : p ∈ s) :
      u p ^ 2 ≤ (if p ∣ h then c p else 1) * (1 + primePairSelbergFactor h p) := by
    obtain ⟨⟨_, hprime⟩, h2⟩ := mem_sieveOddPrimes.mp hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast h2
    have hu : u p = p / ((p : ℝ) - 1) := by
      unfold u
      field_simp (disch := linarith)
    have heq : (if p ∣ h then c p else 1) * (1 + primePairSelbergFactor h p) =
        (p : ℝ) / (p - 2) := by
      rw [primePairSelbergFactor, rootCount_prime hprime]
      unfold c
      split_ifs <;> push_cast <;> field_simp (disch := linarith) <;> ring
    rw [heq, hu, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)).2
    nlinarith only [hp']
  have hprod : (∏ p ∈ s, u p) ^ 2 ≤ primePairWeight h *
      ∏ p ∈ s, (1 + primePairSelbergFactor h p) := by
    rw [← prod_pow]
    calc _ ≤ ∏ p ∈ s, ((if p ∣ h then c p else 1) * (1 + primePairSelbergFactor h p)) :=
          prod_le_prod (fun p _ => sq_nonneg (u p)) hfactor
      _ ≤ _ := by
        rw [prod_mul_distrib]
        apply mul_le_mul_of_nonneg_right hw
        refine prod_nonneg fun p hp => ?_
        have hm := mem_sieveOddPrimes.mp hp
        linarith [factor_nonneg (h := h) hm.1.2 hm.2]
  have h0 : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hsquare := sq_le_sq' (by linarith : -(2 * ∏ p ∈ s, u p) ≤ Real.log (R + 1)) hlog
  change _ ≤ 4 * primePairWeight h * ∏ p ∈ s, (1 + primePairSelbergFactor h p)
  linarith

private theorem truncated_mass (h R : ℕ) (hR : 2 ≤ R) :
    (∏ p ∈ sieveOddPrimes R, (1 + primePairSelbergFactor h p)) ≤
      2 * primePairSelbergDenom h R (R ^ 8) := by
  let s := sieveOddPrimes R
  let g := primePairSelbergFactor h
  let q (p : ℕ) : ℝ := (rootCount h p : ℝ) / p
  let w (t : Finset ℕ) : ℝ := ∏ p ∈ t, g p
  let m (t : Finset ℕ) := ∏ p ∈ t, p
  let Z := ∏ p ∈ s, (1 + g p)
  have hsprime {p : ℕ} (hp : p ∈ s) : p.Prime := (mem_sieveOddPrimes.mp hp).1.2
  have hg0 {p : ℕ} (hp : p ∈ s) : 0 ≤ g p :=
    factor_nonneg (hsprime hp) (mem_sieveOddPrimes.mp hp).2
  have hw0 {t : Finset ℕ} (ht : t ∈ s.powerset) : 0 ≤ w t :=
    prod_nonneg fun _ hp => hg0 (mem_powerset.mp ht hp)
  have hZ0 : 0 ≤ Z := prod_nonneg fun p hp => by linarith [hg0 hp]
  have hg (p : ℕ) (hp : p ∈ s) : g p = (1 + g p) * q p := by
    have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_sieveOddPrimes.mp hp).2
    dsimp [g, q, primePairSelbergFactor]
    rw [rootCount_prime (hsprime hp)]
    split_ifs <;> push_cast <;> field_simp (disch := linarith) <;> ring
  have hmean : ∑ p ∈ s, q p * Real.log p ≤ 4 * Real.log R := by
    calc ∑ p ∈ s, q p * Real.log p ≤ 2 * ∑ p ∈ s, Real.log p / p := by
          rw [mul_sum]
          refine sum_le_sum fun p hp => ?_
          have hr : (rootCount h p : ℝ) ≤ 2 := by
            rw [rootCount_prime (hsprime hp)]
            split_ifs <;> norm_num
          have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg _
          have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (Nat.cast_nonneg p)) hl
          simpa only [q, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      _ ≤ _ := by
        linarith [sum_log_div_prime_le (R := R) (by omega) s (filter_subset _ _)]
  have hmom : ∑ t ∈ s.powerset, w t * (∑ p ∈ t, Real.log p) ≤ Z * (4 * Real.log R) := by
    rw [show (∑ t ∈ s.powerset, w t * (∑ p ∈ t, Real.log p)) =
      Z * ∑ p ∈ s, q p * Real.log p from subset_moment s g q _ hg]
    exact mul_le_mul_of_nonneg_left hmean hZ0
  let good := s.powerset.filter (fun t => m t ≤ R ^ 8)
  let bad := s.powerset.filter (fun t => ¬ m t ≤ R ^ 8)
  have htail : (8 * Real.log R) * (∑ t ∈ bad, w t) ≤ Z * (4 * Real.log R) := by
    rw [mul_sum]
    apply le_trans _ hmom
    calc ∑ t ∈ bad, 8 * Real.log R * w t ≤ ∑ t ∈ bad, w t * (∑ p ∈ t, Real.log p) := by
          refine sum_le_sum fun t ht => ?_
          obtain ⟨hts, hsize⟩ := mem_filter.mp ht
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (R : ℝ) ^ 8)
            (by exact_mod_cast (lt_of_not_ge hsize).le : (R : ℝ) ^ 8 ≤ (m t : ℝ))
          rw [Real.log_pow] at hlog
          change _ ≤ Real.log (↑(∏ p ∈ t, p : ℕ) : ℝ) at hlog
          rw [Nat.cast_prod, Real.log_prod (fun p hp =>
            Nat.cast_ne_zero.mpr (hsprime (mem_powerset.mp hts hp)).ne_zero)] at hlog
          simpa only [Nat.cast_ofNat, mul_comm] using mul_le_mul_of_nonneg_right hlog (hw0 hts)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ =>
        mul_nonneg (hw0 ht) (sum_nonneg fun p _ => Real.log_natCast_nonneg p)
  have hsplit : (∑ t ∈ good, w t) + ∑ t ∈ bad, w t = Z := by
    simpa only [good, bad, Z, prod_one_add, w] using
      sum_filter_add_sum_filter_not s.powerset (fun t => m t ≤ R ^ 8) w
  have hlogpos : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hkeep : Z ≤ 2 * ∑ t ∈ good, w t := by
    have h2 : 2 * (∑ t ∈ bad, w t) ≤ Z := by
      apply le_of_mul_le_mul_left (a := 4 * Real.log R) _ (by positivity)
      linarith only [htail]
    linarith only [h2, hsplit]
  have hprimes {t : Finset ℕ} (ht : t ⊆ s) : (m t).primeFactors = t :=
    Nat.primeFactors_prod fun _ hp => hsprime (ht hp)
  have hm0 : m s ≠ 0 := prod_ne_zero_iff.mpr fun _ hp => (hsprime hp).ne_zero
  have hinj : Set.InjOn m (good : Set (Finset ℕ)) := by
    intro t ht u hu he
    rw [← hprimes (mem_powerset.mp (mem_filter.mp ht).1),
      ← hprimes (mem_powerset.mp (mem_filter.mp hu).1), he]
  have himage : good.image m ⊆ (m s).divisors.filter (· ≤ R ^ 8) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    obtain ⟨hts, hmt⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset t s id (mem_powerset.mp hts), hm0⟩, hmt⟩
  have hgood : ∑ t ∈ good, w t ≤ primePairSelbergDenom h R (R ^ 8) := by
    calc ∑ t ∈ good, w t = ∑ d ∈ good.image m, ∏ p ∈ d.primeFactors, g p := by
          rw [sum_image hinj]
          exact sum_congr rfl fun t ht => by
            rw [hprimes (mem_powerset.mp (mem_filter.mp ht).1)]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg himage
        intro d hd _
        have hsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hm0
        rw [hprimes (t := s) Subset.rfl] at hsub
        exact prod_nonneg fun _ hp => hg0 (hsub hp)
  exact hkeep.trans (by linarith only [hgood])

/-- For a positive shift, the truncated prime-pair Selberg denominator absorbs the
square of the logarithm with an absolute factor eight and the shift weight `W(h)`. -/
theorem log_sq_le_eight_mul_primePairSelbergDenom {h R : ℕ} (hh : 0 < h) (hR : 2 ≤ R) :
    Real.log (R + 1) ^ 2 ≤ 8 * primePairWeight h * primePairSelbergDenom h R (R ^ 8) := by
  have hw : 0 ≤ primePairWeight h := by
    refine prod_nonneg fun p hp => ?_
    have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  calc _ ≤ _ := eulerProduct_le_weight hh hR
    _ ≤ 4 * primePairWeight h * (2 * primePairSelbergDenom h R (R ^ 8)) :=
      mul_le_mul_of_nonneg_left (truncated_mass h R hR) (by positivity)
    _ = _ := by ring

end ErdosSwarm.Erdos5
