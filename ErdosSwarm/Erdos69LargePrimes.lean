import ErdosSwarm.Erdos69RationalPhase
import Mathlib.NumberTheory.PrimeCounting

/-!
# Removing large primes from an affine progression

Primes through the progression length are bounded by the one-residue count.
Above that length, the product of the prime divisors bounds their number.
-/

namespace ErdosSwarm.Erdos69

open Finset

/-- The number of prime factors surviving the cutoff and coprime to the step. -/
def largePrimeCount (Y Q n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p ↦ Y < p ∧ ¬ p ∣ Q).card

private theorem card_veryLarge_primes_le {n M : ℕ} (hn : 0 < n) (hnM : n ≤ M ^ 2) :
    (n.primeFactors.filter fun p ↦ M < p).card ≤ 2 := by
  let A := n.primeFactors.filter fun p ↦ M < p
  have hpow : (M + 1) ^ A.card ≤ n := calc
    _ = ∏ _p ∈ A, (M + 1) := by simp
    _ ≤ ∏ p ∈ A, p := prod_le_prod' fun p hp ↦ (mem_filter.mp hp).2
    _ ≤ _ := Nat.le_of_dvd hn
      ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  by_contra! h
  have hpow' : (M + 1) ^ 3 ≤ n :=
    (Nat.pow_le_pow_right (by omega) h).trans hpow
  have : M ^ 2 < (M + 1) ^ 3 := by
    have hlt : M ^ 2 < (M + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact hlt.trans_le (Nat.pow_le_pow_right (by positivity) (by decide))
  omega

private theorem card_filter_primeFactors_middle {n Y Q M : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.filter fun p ↦ Y < p ∧ (¬ p ∣ Q) ∧ p ≤ M).card =
      ∑ p ∈ (Ioc Y M).filter (fun p ↦ p.Prime ∧ ¬ p ∣ Q), if p ∣ n then (1 : ℕ) else 0 := by
  rw [← sum_filter, ← card_eq_sum_ones]
  congr 1
  ext p
  simp only [mem_filter, mem_Ioc, Nat.mem_primeFactors_of_ne_zero hn]
  tauto

/-- Average number of surviving large primes on a positive affine progression. -/
theorem sum_largePrimeCount_le {Y Q b M : ℕ} (hb : 0 < b) (hM : 0 < M)
    (hcap : ∀ t < M, b + Q * t ≤ M ^ 2) :
    (∑ t ∈ range M, (largePrimeCount Y Q (b + Q * t) : ℝ)) / (M : ℝ) ≤
      (∑ p ∈ (Ioc Y M).filter Nat.Prime, (p : ℝ)⁻¹) + 3 := by
  classical
  let S := (Ioc Y M).filter (fun p ↦ p.Prime ∧ ¬ p ∣ Q)
  have hsplit (t : ℕ) (ht : t ∈ range M) :
      (largePrimeCount Y Q (b + Q * t) : ℝ) ≤
        (∑ p ∈ S, if p ∣ b + Q * t then (1 : ℝ) else 0) + 2 := by
    let n := b + Q * t
    have hn : 0 < n := hb.trans_le (Nat.le_add_right _ _)
    have hsub : n.primeFactors.filter (fun p ↦ Y < p ∧ ¬p ∣ Q) ⊆
        (n.primeFactors.filter (fun p ↦ Y < p ∧ (¬p ∣ Q) ∧ p ≤ M)) ∪
        (n.primeFactors.filter (fun p ↦ M < p)) := by
      intro p hp
      simp only [mem_filter, mem_union] at *
      by_cases hpM : p ≤ M
      · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2, hpM⟩
      · exact Or.inr ⟨hp.1, lt_of_not_ge hpM⟩
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h' := card_veryLarge_primes_le hn (hcap t (mem_range.mp ht))
    have hmid := card_filter_primeFactors_middle (Y := Y) (Q := Q) (M := M) hn.ne'
    change (largePrimeCount Y Q n : ℝ) ≤ (∑ p ∈ S, if p ∣ n then (1 : ℝ) else 0) + 2
    exact_mod_cast (show largePrimeCount Y Q n ≤ (∑ p ∈ S, if p ∣ n then 1 else 0) + 2 by
      exact h.trans (add_le_add (by rw [hmid]) h'))
  have hcount (p : ℕ) (hp : p ∈ S) :
      (∑ t ∈ range M, if p ∣ b + Q * t then (1 : ℝ) else 0) ≤ M * (p : ℝ)⁻¹ + 1 := by
    have hpr := (mem_filter.mp hp).2
    have hcop := hpr.1.coprime_iff_not_dvd.mpr hpr.2
    have hcount := affine_dvd_count_le (b := b) (M := M) hcop
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact (by exact_mod_cast hcount : (_ : ℝ) ≤ ((M / p : ℕ) : ℝ) + 1).trans
      (add_le_add_left (by simpa [div_eq_mul_inv] using (Nat.cast_div_le (α := ℝ) (m := M) (n := p))) _)
  have hcard : (S.card : ℝ) ≤ M := by
    exact_mod_cast (card_le_card (show S ⊆ Icc 1 M by
      intro p hp
      have h := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega, h.2⟩)).trans (by simp)
  have hsum :
      (∑ t ∈ range M, (largePrimeCount Y Q (b + Q * t) : ℝ)) ≤
        (M : ℝ) * (∑ p ∈ (Ioc Y M).filter Nat.Prime, (p : ℝ)⁻¹) + 3 * M := calc
    _ ≤ ∑ t ∈ range M, ((∑ p ∈ S, if p ∣ b + Q * t then (1 : ℝ) else 0) + 2) :=
      sum_le_sum hsplit
    _ = (∑ p ∈ S, ∑ t ∈ range M, if p ∣ b + Q * t then (1 : ℝ) else 0) + 2 * M := by
      rw [sum_add_distrib, sum_comm (s := range M) (t := S)]
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ (∑ p ∈ S, ((M : ℝ) * (p : ℝ)⁻¹ + 1)) + 2 * M :=
      add_le_add_left (sum_le_sum hcount) _
    _ = (M : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹) + (S.card : ℝ) + 2 * M := by
      simp [sum_add_distrib, mul_sum, nsmul_eq_mul]
    _ ≤ _ := by
      have hS : S ⊆ (Ioc Y M).filter Nat.Prime := fun p hp ↦
        mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
      have hmono : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ∑ p ∈ (Ioc Y M).filter Nat.Prime, (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ by positivity)
      linarith [mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg M)]
  apply (div_le_iff₀ (show 0 < (M : ℝ) by exact_mod_cast hM)).mpr
  linarith [hsum]

end ErdosSwarm.Erdos69
