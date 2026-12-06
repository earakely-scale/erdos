import ErdosSwarm.Erdos929
import ErdosSwarm.Erdos955PrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A sieve for primes dividing an integer exactly once

Modulo `p²`, the residues surviving the sieve at `p` are the units and zero.
The Chinese remainder theorem multiplies these counts over any finite set of primes.
Arbitrarily large sums of prime reciprocals then give arbitrarily small densities.
Using primes congruent to `-1` modulo `m` shows that `m` divides the sum of divisors
of almost every integer.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open scoped Topology ArithmeticFunction.sigma

/-- Two predicates with coprime periods occupy a product of residue classes. -/
private theorem count_and_of_coprime_periods {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {f g : ℕ → Prop} [DecidablePred f] [DecidablePred g]
    (hf : Function.Periodic f a) (hg : Function.Periodic g b) :
    Nat.count (fun n => f n ∧ g n) (a * b) = Nat.count f a * Nat.count g b := by
  simp only [Nat.count_eq_card_filter_range, ← card_product]
  apply card_nbij (fun n : ℕ => (n % a, n % b))
  · intro n hn
    obtain ⟨_, hfn, hgn⟩ := mem_filter.mp hn
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),
      (hf.map_mod_nat n).symm ▸ hfn⟩, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb),
      (hg.map_mod_nat n).symm ▸ hgn⟩⟩
  · intro n hn m hm heq
    apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp (mem_filter.mp hn).1)
      (mem_range.mp (mem_filter.mp hm).1)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    obtain ⟨hia, hfi⟩ := mem_filter.mp hi
    obtain ⟨hjb, hgj⟩ := mem_filter.mp hj
    let n := Nat.chineseRemainder hab i j
    have hna : (n : ℕ) % a = i := Eq.trans n.prop.1 (Nat.mod_eq_of_lt (mem_range.mp hia))
    have hnb : (n : ℕ) % b = j := Eq.trans n.prop.2 (Nat.mod_eq_of_lt (mem_range.mp hjb))
    refine ⟨n, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne'),
      ?_, ?_⟩, Prod.ext hna hnb⟩
    · rwa [← hf.map_mod_nat n, hna]
    · rwa [← hg.map_mod_nat n, hnb]

/-- The product of the prime squares is a period of the finite sieve. -/
theorem periodic_no_prime_divides_once (S : Finset ℕ) :
    Function.Periodic (fun n : ℕ => ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n) (∏ p ∈ S, p ^ 2) := by
  intro n
  apply propext
  refine forall₂_congr fun p hp => ?_
  have hsq := dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp
  rw [Nat.dvd_add_left hsq, Nat.dvd_add_left ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq)]

private theorem count_prime_square_condition {p : ℕ} (hp : p.Prime) :
    Nat.count (fun n : ℕ => p ∣ n → p ^ 2 ∣ n) (p ^ 2) = p * (p - 1) + 1 := by
  have hpos := pow_pos hp.pos 2
  have hunits (n : ℕ) : (p ^ 2).Coprime n ↔ ¬p ∣ n := by
    rw [Nat.coprime_pow_left_iff (by decide : 0 < 2), hp.coprime_iff_not_dvd]
  have hclasses : (range (p ^ 2)).filter (fun n => p ∣ n → p ^ 2 ∣ n) =
      insert 0 ((range (p ^ 2)).filter (fun n => (p ^ 2).Coprime n)) := by
    ext n
    simp only [mem_filter, mem_range, mem_insert, hunits]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hpos]
    · simp only [hn.ne', false_or]
      exact and_congr_right fun hlt => ⟨fun h hd =>
        (Nat.not_dvd_of_pos_of_lt hn hlt) (h hd), fun h hd => (h hd).elim⟩
  rw [Nat.count_eq_card_filter_range, hclasses, card_insert_of_notMem (by simp [hunits]),
    ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ hp 1, pow_one]

/-- Exact number of surviving residues in one period of the finite sieve. -/
theorem count_no_prime_divides_once (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.count (fun n : ℕ => ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n) (∏ p ∈ S, p ^ 2) =
      ∏ p ∈ S, (p * (p - 1) + 1) := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.count_eq_card_filter_range]
  | @insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hpr (q) (hq : q ∈ S) := hS q (mem_insert_of_mem hq)
    have hcop : (p ^ 2).Coprime (∏ q ∈ S, q ^ 2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (((Nat.coprime_primes hp (hpr q hq)).mpr
        (fun h => hpS (h ▸ hq))).pow_left 2).pow_right 2
    simp only [prod_insert hpS, forall_mem_insert]
    have hperiod : Function.Periodic (fun n : ℕ => p ∣ n → p ^ 2 ∣ n) (p ^ 2) := by
      simpa using periodic_no_prime_divides_once {p}
    rw [count_and_of_coprime_periods (pow_pos hp.pos 2)
      (prod_pos fun q hq => pow_pos (hpr q hq).pos 2) hcop
      hperiod (periodic_no_prime_divides_once S),
      count_prime_square_condition hp, ih hpr]

/-- The exact density of integers avoiding a prime divisor of exponent one from `S`. -/
theorem hasDensity_no_prime_divides_once_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    {n : ℕ | ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n}.HasDensity
      (∏ p ∈ S, (1 - (p : ℝ)⁻¹ + (p : ℝ)⁻¹ ^ 2)) := by
  convert ErdosSwarm.Erdos929.hasDensity_of_periodic
    (prod_pos fun p hp => pow_pos (hS p hp).pos 2) (periodic_no_prime_divides_once S) using 1
  rw [count_no_prime_divides_once S hS, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hne : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hS p hp).pos, Nat.cast_one, Nat.cast_pow]
  field_simp

/-- The excluded fraction `1/p - 1/p²` is at least `1/(2p)` for every prime. -/
private theorem sieve_product_le_exp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹ + (p : ℝ)⁻¹ ^ 2) ≤
      Real.exp (-(∑ p ∈ S, (p : ℝ)⁻¹) / 2) := by
  have hhalf (p) (hp : p ∈ S) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using
      inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (hS p hp).two_le : (2 : ℝ) ≤ p)
  rw [← sum_neg_distrib, sum_div, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    linarith [hhalf p hp, sq_nonneg (p : ℝ)⁻¹]
  · intro p hp
    nlinarith only [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (sub_nonneg.mpr (hhalf p hp)),
      Real.add_one_le_exp (-(p : ℝ)⁻¹ / 2)]

/-- Inclusion of sets of naturals preserves their partial densities at every cutoff. -/
theorem partialDensity_mono_nat {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    A.partialDensity Set.univ N ≤ B.partialDensity Set.univ N := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ h) ((Set.finite_Iio N).inter_of_right _))) (Nat.cast_nonneg N)

/-- Inclusion of sets of naturals preserves the order of their lower densities. -/
theorem lowerDensity_mono_nat {A B : Set ℕ} (h : A ⊆ B) : A.lowerDensity ≤ B.lowerDensity :=
  liminf_le_liminf (.of_forall (partialDensity_mono_nat h))
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
    (isCoboundedUnder_ge_of_le atTop (B.partialDensity_le_one Set.univ))

/-- A set contained in supersets of arbitrarily small natural density has density zero. -/
theorem hasDensity_zero_of_arbitrarily_small_supersets {A : Set ℕ}
    (h : ∀ ε > 0, ∃ (B : Set ℕ) (d : ℝ), A ⊆ B ∧ B.HasDensity d ∧ d < ε) :
    A.HasDensity 0 := by
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun N => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨B, d, hsub, hden, hd⟩ := h ε hε
  exact (hden.eventually_lt_const hd).mono fun N hN => (partialDensity_mono_nat hsub N).trans_lt hN

/-- A set has upper Buck density zero if periodic sets of arbitrarily small natural
density contain it. Each period must be positive. -/
def HasBuckDensityZero (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (P : ℕ → Prop) (d : ℝ),
    0 < m ∧ Function.Periodic P m ∧ A ⊆ {n | P n} ∧ {n | P n}.HasDensity d ∧ d < ε

/-- A periodic cover also covers every subset. -/
theorem HasBuckDensityZero.mono {A B : Set ℕ} (hB : HasBuckDensityZero B) (hAB : A ⊆ B) :
    HasBuckDensityZero A := by
  intro ε hε
  obtain ⟨m, P, d, hm, hP, hsub, hd, hlt⟩ := hB ε hε
  exact ⟨m, P, d, hm, hP, hAB.trans hsub, hd, hlt⟩

/-- Upper Buck density zero implies natural density zero. -/
theorem HasBuckDensityZero.hasDensity_zero {A : Set ℕ} (hA : HasBuckDensityZero A) :
    A.HasDensity 0 := by
  apply hasDensity_zero_of_arbitrarily_small_supersets
  intro ε hε
  obtain ⟨_, P, d, _, _, hsub, hd, hlt⟩ := hA ε hε
  exact ⟨{n | P n}, d, hsub, hd, hlt⟩

section

variable {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
  (htail : ∀ (Y : ℕ) (B : ℝ), ∃ S : Finset ℕ,
    (∀ p ∈ S, p ∈ P ∧ Y < p) ∧ B < ∑ p ∈ S, (p : ℝ)⁻¹)

include hP htail

/-- Above any cutoff, a finite set of sieving primes leaves density less than `ε`. -/
theorem exists_finset_no_prime_divides_once_density_lt (Y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p ∈ P ∧ Y < p) ∧
      ∃ d < ε, {n : ℕ | ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n}.HasDensity d := by
  obtain ⟨S, hS, hsum⟩ := htail Y (-2 * Real.log ε)
  have hp (p) (hp : p ∈ S) := hP p (hS p hp).1
  refine ⟨S, hS, _, ?_, hasDensity_no_prime_divides_once_finset S hp⟩
  calc
    _ ≤ Real.exp (-(∑ p ∈ S, (p : ℝ)⁻¹) / 2) := sieve_product_le_exp S hp
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- Each finite prime-square sieve is a periodic cover of the integers that avoid a
prime divisor of exponent one from `P`. -/
theorem hasBuckDensityZero_no_prime_divides_once :
    HasBuckDensityZero {n : ℕ | ∀ p ∈ P, p ∣ n → p ^ 2 ∣ n} := by
  intro ε hε
  obtain ⟨S, hS, d, hd, hden⟩ := exists_finset_no_prime_divides_once_density_lt hP htail 0 hε
  exact ⟨_, _, d, prod_pos (fun p hp => pow_pos (hP p (hS p hp).1).pos 2),
    periodic_no_prime_divides_once S, fun _ hn p hp => hn p (hS p hp).1, hden, hd⟩

/-- If the reciprocal primes in `P` have unbounded tails, almost every integer has
a prime divisor from `P` with exponent one. -/
theorem hasDensity_zero_no_prime_divides_once :
    {n : ℕ | ∀ p ∈ P, p ∣ n → p ^ 2 ∣ n}.HasDensity 0 :=
  (hasBuckDensityZero_no_prime_divides_once hP htail).hasDensity_zero

end

/-- A prime divisor of exponent one contributes its successor as a divisor of `σ₁(n)`. -/
theorem succ_dvd_sigma_one_of_prime_dvd_once {p n : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hsq : ¬p ^ 2 ∣ n) : p + 1 ∣ σ 1 n := by
  obtain ⟨k, rfl⟩ := hpn
  have hk : ¬p ∣ k := fun h => hsq (by simpa [pow_two] using Nat.mul_dvd_mul_left p h)
  have hσ : σ 1 p = p + 1 := by
    simpa [add_comm] using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hk), hσ]
  exact dvd_mul_right _ _

/-- Almost every integer has a prime factor of exponent one in any given
invertible residue class, with an exceptional set of upper Buck density zero. -/
theorem hasBuckDensityZero_no_prime_divides_once_in_residueClass {m : ℕ} (hm : 0 < m)
    {a : ZMod m} (ha : IsUnit a) :
    HasBuckDensityZero {n : ℕ | ∀ p : ℕ, p.Prime ∧ (p : ZMod m) = a → p ∣ n → p ^ 2 ∣ n} := by
  apply hasBuckDensityZero_no_prime_divides_once
    (P := {p : ℕ | p.Prime ∧ (p : ZMod m) = a}) (fun _ hp => hp.1)
  intro Y B
  obtain ⟨S, hS, hsum⟩ := exists_finset_prime_reciprocals_in_residueClass_gt hm ha Y B
  exact ⟨S, fun p hp => ⟨⟨(hS p hp).1, (hS p hp).2.2⟩, (hS p hp).2.1⟩, hsum⟩

/-- The exception to divisibility of the divisor sum has upper Buck density zero. -/
theorem hasBuckDensityZero_not_dvd_sigma_one {m : ℕ} (hm : 0 < m) :
    HasBuckDensityZero {n : ℕ | ¬m ∣ σ 1 n} := by
  let P : Set ℕ := {p | p.Prime ∧ (p : ZMod m) = -1}
  have hden := hasBuckDensityZero_no_prime_divides_once_in_residueClass hm
    (a := (-1 : ZMod m)) isUnit_one.neg
  have hsub : {n : ℕ | ¬m ∣ σ 1 n} ⊆ {n : ℕ | ∀ p ∈ P, p ∣ n → p ^ 2 ∣ n} := by
    intro n hn p hp hpn
    by_contra hsq
    have hd : m ∣ p + 1 := (CharP.cast_eq_zero_iff (ZMod m) m _).mp (by simp [hp.2])
    exact hn (hd.trans (succ_dvd_sigma_one_of_prime_dvd_once hp.1 hpn hsq))
  exact hden.mono hsub

/-- Every positive modulus divides the sum of divisors of almost every natural number. -/
theorem hasDensity_zero_not_dvd_sigma_one {m : ℕ} (hm : 0 < m) :
    {n : ℕ | ¬m ∣ σ 1 n}.HasDensity 0 :=
  (hasBuckDensityZero_not_dvd_sigma_one hm).hasDensity_zero

end ErdosSwarm.Erdos955
