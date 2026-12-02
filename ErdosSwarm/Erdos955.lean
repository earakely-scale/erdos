import FormalConjectures.ErdosProblems.«955»
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev

/-!
# Proper divisor sums for Erdős problem 955

A composite natural number has a proper divisor at least as large as its square root.
Together with the divisor `1`, this bounds the composite preimages of bounded sets.
Chebyshev's prime-counting bound then gives natural density zero for finite-target preimages.
Counting multiples bounds the tail of the normalized proper-divisor sum.
Cauchy–Schwarz over the outputs above `1` bounds a finite preimage count by squared fibre sizes.
-/

namespace ErdosSwarm.Erdos955

open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- The upstream aliquot sum is the sum over the proper divisors. -/
theorem s_eq_sum_properDivisors (n : ℕ) : s n = ∑ d ∈ n.properDivisors, d := by
  rw [_root_.Erdos955.s, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]

theorem s_prime {p : ℕ} (hp : p.Prime) : s p = 1 := by
  rw [s_eq_sum_properDivisors, Nat.properDivisors_eq_singleton_one_iff_prime.mpr hp,
    Finset.sum_singleton]

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = 1 + p := by
  simpa [add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)

theorem s_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    s (p * q) = p + q + 1 := by
  rw [_root_.Erdos955.s,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).mpr hne),
    sigma_one_prime hp, sigma_one_prime hq]
  have h : (1 + p) * (1 + q) = (p + q + 1) + p * q := by ring
  rw [h, Nat.add_sub_cancel]

theorem sqrt_lt_s {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime) : n.sqrt < s n := by
  have hnpos : 0 < n := by omega
  have hmin := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨d, hprod⟩ := Nat.minFac_dvd n
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hnpos.ne' (by simpa [h] using hprod)
  have hmin_le : n.minFac ≤ d := by
    have hsq : n.minFac * n.minFac ≤ n.minFac * d :=
      (by simpa only [pow_two] using Nat.minFac_sq_le_self hnpos hcomp :
        n.minFac * n.minFac ≤ n).trans_eq hprod
    exact Nat.le_of_mul_le_mul_left hsq hmin.pos
  have hd : 1 < d := hmin.one_lt.trans_le hmin_le
  have hdlt : d < n := by
    calc
      d = 1 * d := (one_mul d).symm
      _ < n.minFac * d := Nat.mul_lt_mul_of_pos_right hmin.one_lt hdpos
      _ = n := hprod.symm
  have hdsqrt : n.sqrt ≤ d := by
    by_contra! h
    have hsq := Nat.sqrt_le n
    exact (not_lt_of_ge hsq) <| calc
      n = n.minFac * d := hprod
      _ ≤ d * d := Nat.mul_le_mul_right d hmin_le
      _ < d * n.sqrt := Nat.mul_lt_mul_of_pos_left h hdpos
      _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ h.le
  have hsubset : ({1, d} : Finset ℕ) ⊆ n.properDivisors := by
    refine Finset.insert_subset_iff.mpr ⟨Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr
      (Nat.mem_properDivisors.mpr ⟨⟨n.minFac, by simpa [mul_comm] using hprod⟩, hdlt⟩)
  have hsum := Finset.sum_le_sum_of_subset hsubset (f := id)
  rw [Finset.sum_insert (by simpa using hd.ne), Finset.sum_singleton] at hsum
  rw [s_eq_sum_properDivisors]
  simpa using (lt_of_lt_of_le (Nat.lt_succ_of_le hdsqrt) (by simpa [add_comm] using hsum))

/-- The preimage of a bounded set lies in the primes together with a bounded interval.
The cutoff includes `1` because `s 1 = 0`. -/
theorem preimage_subset_primes_union_Iic {A : Set ℕ} {M : ℕ} (hA : A ⊆ Set.Iic M) :
    {n | s n ∈ A} ⊆ {n | n.Prime} ∪ Set.Iic (max 1 (M ^ 2)) := by
  intro n hn
  by_cases hp : n.Prime
  · exact Or.inl hp
  right
  change n ≤ max 1 (M ^ 2)
  by_cases hlarge : 1 < n
  · have hs : s n ≤ M := hA hn
    exact (Nat.sqrt_lt'.mp ((sqrt_lt_s hlarge hp).trans_le hs)).le.trans (le_max_right _ _)
  · exact (Nat.le_of_not_gt hlarge).trans (le_max_left _ _)

/-- For a positive cutoff the preimage bound uses the interval up to `M ^ 2`. -/
theorem preimage_subset_primes_union_Iic_sq {A : Set ℕ} {M : ℕ} (hM : 0 < M)
    (hA : A ⊆ Set.Iic M) : {n | s n ∈ A} ⊆ {n | n.Prime} ∪ Set.Iic (M ^ 2) := by
  simpa only [max_eq_right (Nat.one_le_pow 2 M hM)] using preimage_subset_primes_union_Iic hA

open Filter
open scoped Topology

/-- The primes have natural density zero by Chebyshev's upper bound. -/
theorem primes_hasDensity_zero : {n : ℕ | n.Prime}.HasDensity 0 := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  refine tendsto_const_nhds.squeeze' (hlog.const_div_atTop (Real.log 4 + 1))
    (.of_forall fun n => by positivity) ?_
  filter_upwards [hbound, eventually_gt_atTop (1 : ℕ)] with n hn hn1
  have hcount : ({p : ℕ | p.Prime} ∩ Set.Iio n).ncard = Nat.primeCounting' n := by
    rw [← Nat.primesBelow_card_eq_primeCounting', ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn1)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, hcount]
  calc
    (Nat.primeCounting' n : ℝ) / n ≤ Nat.primeCounting n / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hnpos.le
      exact_mod_cast Nat.monotone_primeCounting' (Nat.le_succ n)
    _ ≤ ((Real.log 4 + 1) * n / Real.log n) / n := by
      apply div_le_div_of_nonneg_right _ hnpos.le
      simpa using hn
    _ = (Real.log 4 + 1) / Real.log n := by
      rw [mul_div_right_comm, mul_div_cancel_right₀ _ hnpos.ne']

/-- The aliquot preimage of a finite target set has natural density zero. -/
theorem preimage_hasDensity_zero_of_finite {A : Set ℕ} (hA : A.Finite) :
    {n | s n ∈ A}.HasDensity 0 := by
  obtain ⟨M, hM⟩ := Set.finite_iff_bddAbove.mp hA
  let B : Set ℕ := Set.Iic (max 1 (M ^ 2))
  have hsub : {n | s n ∈ A} ⊆ {n | n.Prime} ∪ B :=
    preimage_subset_primes_union_Iic hM
  have hB : B.HasDensity 0 := Nat.hasDensity_zero_of_finite (Set.finite_Iic _)
  have hsum : Tendsto (fun n : ℕ =>
      {p : ℕ | p.Prime}.partialDensity Set.univ n + B.partialDensity Set.univ n)
      atTop (𝓝 0) := by
    simpa using primes_hasDensity_zero.add hB
  refine tendsto_const_nhds.squeeze hsum (fun n => by positivity) fun n => ?_
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  exact (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub)
    ((Set.finite_Iio n).inter_of_right _)).trans (by
      rw [Set.union_inter_distrib_right]
      exact Set.ncard_union_le _ _)

open Finset

private theorem sigma_div_eq_sum_inv {n : ℕ} (hn : 0 < n) :
    (σ 1 n : ℝ) / n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, sum_div,
    ← Nat.sum_div_divisors n (fun d => (d : ℝ) / n)]
  apply sum_congr rfl
  intro d hd
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  field_simp

private theorem sum_inv_sq_le_two (X : ℕ) :
    ∑ d ∈ Ioc 0 X, (d : ℝ)⁻¹ ^ 2 ≤ 2 := by
  have hinterval : Ioc 0 X = Ioo 0 (X + 1) := by
    ext d
    simp
  simpa [hinterval, inv_pow] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (X + 1))

private theorem sum_sigma_div_le (X : ℕ) :
    ∑ n ∈ Ioc 0 X, (σ 1 n : ℝ) / n ≤ 2 * X := by
  calc
    _ = ∑ n ∈ Ioc 0 X, ∑ d ∈ Ioc 0 X, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
      rw [sigma_div_eq_sum_inv hn0, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_mem_divisors
        (Nat.mem_divisors.mpr ⟨hd, hn0.ne'⟩), (Nat.le_of_dvd hn0 hd).trans hnX⟩, hd⟩,
        fun ⟨_, hd⟩ => ⟨hd, hn0.ne'⟩⟩
    _ = ∑ d ∈ Ioc 0 X, (↑(X / d : ℕ) : ℝ) * (d : ℝ)⁻¹ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ d ∈ Ioc 0 X, (X : ℝ) * (d : ℝ)⁻¹ ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
      have hquot : (↑(X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
        apply (le_div_iff₀ hd0).2
        exact_mod_cast Nat.div_mul_le_self X d
      calc
        _ ≤ (X : ℝ) / d * (d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hquot (inv_nonneg.mpr hd0.le)
        _ = _ := by ring
    _ ≤ 2 * X := by
      rw [← mul_sum, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (sum_inv_sq_le_two X) (by positivity)

/-- At most `2 * X / C` integers in `(0, X]` have proper-divisor sum exceeding `C * n`. -/
theorem card_tail_le (X : ℕ) {C : ℝ} (hC : 0 < C) :
    (↑((Ioc 0 X).filter (fun n => C * n < (s n : ℝ))).card : ℝ) ≤
      2 * X / C := by
  classical
  let tail := (Ioc 0 X).filter (fun n => C * n < (s n : ℝ))
  change (tail.card : ℝ) ≤ _
  apply (le_div_iff₀ hC).2
  calc
    _ = ∑ _ ∈ tail, C := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ tail, (σ 1 n : ℝ) / n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnI, htail⟩ := mem_filter.mp hn
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Ioc.mp hnI).1
      apply (le_div_iff₀ hn0).2
      exact htail.le.trans (by exact_mod_cast Nat.sub_le (σ 1 n) n)
    _ ≤ ∑ n ∈ Ioc 0 X, (σ 1 n : ℝ) / n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 * X := sum_sigma_div_le X

/-- Finite collision inequality away from the outputs `0` and `1`.

Among `n < X`, the number whose aliquot sum lies in `A ∩ (1, Y)`, squared, is at most the size of
`A ∩ (1, Y)` times the sum over `1 < y < Y` of the squared fibre sizes `#{n < X | s n = y}`.
The outputs `0` and `1` are left out because the fibre over `1` contains every prime below `X`.
Nothing is assumed about `X`, `Y` or `A`. -/
theorem card_preimage_sq_le_card_mul_sum_fiber_sq (X Y : ℕ) (A : Set ℕ) [DecidablePred (· ∈ A)] :
    ((range X).filter (fun n => 1 < s n ∧ s n < Y ∧ s n ∈ A)).card ^ 2 ≤
      ((range Y).filter (fun y => 1 < y ∧ y ∈ A)).card *
        ∑ y ∈ (range Y).filter (fun y => 1 < y),
          ((range X).filter (fun n => s n = y)).card ^ 2 := by
  set D := (range X).filter (fun n => 1 < s n ∧ s n < Y ∧ s n ∈ A) with hD
  set B := (range Y).filter (fun y => 1 < y ∧ y ∈ A) with hB
  have hmaps : (D : Set ℕ).MapsTo s B := by
    intro n hn
    obtain ⟨-, h1, hY, hA⟩ := mem_filter.mp (mem_coe.mp hn)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hY, h1, hA⟩)
  have hfiber : ∀ y ∈ B,
      (D.filter (fun n => s n = y)).card = ((range X).filter (fun n => s n = y)).card := by
    intro y hy
    obtain ⟨hyY, h1, hA⟩ := mem_filter.mp hy
    congr 1
    ext n
    simp only [hD, mem_filter]
    constructor
    · rintro ⟨⟨hn, -⟩, rfl⟩
      exact ⟨hn, rfl⟩
    · rintro ⟨hn, rfl⟩
      exact ⟨⟨hn, h1, mem_range.mp hyY, hA⟩, rfl⟩
  calc
    D.card ^ 2 = (∑ y ∈ B, ((range X).filter (fun n => s n = y)).card) ^ 2 := by
      rw [card_eq_sum_card_fiberwise hmaps, sum_congr rfl hfiber]
    _ ≤ B.card * ∑ y ∈ B, ((range X).filter (fun n => s n = y)).card ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ B.card * ∑ y ∈ (range Y).filter (fun y => 1 < y),
          ((range X).filter (fun n => s n = y)).card ^ 2 := by
      refine Nat.mul_le_mul_left _ (sum_le_sum_of_subset fun y hy => ?_)
      obtain ⟨hyY, h1, -⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyY, h1⟩

end ErdosSwarm.Erdos955
