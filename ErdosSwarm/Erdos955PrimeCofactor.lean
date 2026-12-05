import ErdosSwarm.Erdos955

/-!
# Counting aliquot preimages by a prime factor

For a factorization `n = m * p` with `p` prime and coprime to `m > 1`, the cofactor and
the aliquot sum determine `n`. Counting these pairs bounds how many inputs up to `X`
have an eligible prime factor above `Y` and their aliquot sum in a finite target.
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- Multiplication by a new prime makes the aliquot sum affine in that prime. -/
theorem s_mul_prime_of_not_dvd {m p : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m) :
    s (m * p) = p * s m + σ 1 m := by
  have hσ (n : ℕ) : σ 1 n = s n + n := by
    rw [s_eq_sum_properDivisors, ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hprod := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hpm).symm
  rw [hσ (m * p), hσ m, hσ p, s_prime hp] at hprod
  rw [hσ m]
  nlinarith only [hprod]

private theorem s_pos_of_one_lt {m : ℕ} (hm : 1 < m) : 0 < s m := by
  rw [s_eq_sum_properDivisors]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)

/-- For a fixed cofactor above one, eligible primes and their aliquot sums have the same order. -/
theorem s_mul_prime_lt_iff {m p q : ℕ} (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    (hpm : ¬p ∣ m) (hqm : ¬q ∣ m) : s (m * p) < s (m * q) ↔ p < q := by
  rw [s_mul_prime_of_not_dvd hp hpm, s_mul_prime_of_not_dvd hq hqm,
    Nat.add_lt_add_iff_right, Nat.mul_lt_mul_right (s_pos_of_one_lt hm)]

/-- Inputs with a prime factor above `Y` of multiplicity one and a cofactor above one. -/
def primeCofactorInputs (X Y : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => s n ∈ B ∧
    ∃ p ∈ n.primeFactors, Y < p ∧ 1 < n / p ∧ ¬p ∣ n / p

theorem mem_primeCofactorInputs {X Y n : ℕ} {B : Finset ℕ} :
    n ∈ primeCofactorInputs X Y B ↔ n ∈ Ioc 0 X ∧ s n ∈ B ∧
      ∃ m p : ℕ, n = m * p ∧ 1 < m ∧ p.Prime ∧ Y < p ∧ ¬p ∣ m := by
  rw [primeCofactorInputs, mem_filter]
  constructor
  · rintro ⟨hn, hB, p, hp, hY, hm, hpm⟩
    exact ⟨hn, hB, n / p, p, (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm,
      hm, Nat.prime_of_mem_primeFactors hp, hY, hpm⟩
  · rintro ⟨hn, hB, m, p, rfl, hm, hp, hY, hpm⟩
    refine ⟨hn, hB, p, Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, ?_⟩, hY, ?_⟩
    · exact ne_of_gt (mem_Ioc.mp hn).1
    · simpa [Nat.mul_div_cancel _ hp.pos] using And.intro hm hpm

/-- Count each input once, including inputs admitting multiple prime factorizations of this form. -/
theorem card_primeCofactorInputs_le (X Y : ℕ) (B : Finset ℕ) :
    (primeCofactorInputs X Y B).card ≤ X / (Y + 1) * B.card := by
  let recover (a : ℕ × ℕ) := a.1 * ((a.2 - σ 1 a.1) / s a.1)
  let pairs := Icc 1 (X / (Y + 1)) ×ˢ B
  have hcover : primeCofactorInputs X Y B ⊆ pairs.image recover := by
    intro n hn
    obtain ⟨hnX, hB, m, p, rfl, hm, hp, hY, hpm⟩ := mem_primeCofactorInputs.mp hn
    have hbound : m ≤ X / (Y + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos Y)).mpr <|
        (Nat.mul_le_mul_left m hY).trans (mem_Ioc.mp hnX).2
    refine mem_image.mpr ⟨(m, s (m * p)), mem_product.mpr ⟨mem_Icc.mpr ⟨hm.le, hbound⟩, hB⟩, ?_⟩
    dsimp [recover]
    rw [s_mul_prime_of_not_dvd hp hpm, Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (s_pos_of_one_lt hm)]
  calc
    _ ≤ (pairs.image recover).card := card_le_card hcover
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs]

open scoped Classical in
/-- The cofactor bound with the factorization stated directly as an existential. -/
theorem card_filter_exists_prime_cofactor_le (X Y : ℕ) (B : Finset ℕ) :
    ((Ioc 0 X).filter fun n => s n ∈ B ∧
      ∃ m p : ℕ, n = m * p ∧ 1 < m ∧ p.Prime ∧ Y < p ∧ ¬p ∣ m).card ≤
      X / (Y + 1) * B.card := by
  calc
    _ = (primeCofactorInputs X Y B).card := by
      congr 1
      ext n
      rw [mem_filter, mem_primeCofactorInputs]
    _ ≤ _ := card_primeCofactorInputs_le X Y B

end ErdosSwarm.Erdos955
