import ErdosSwarm.Erdos955

/-!
# Aliquot sums of coprime factors

Fix a divisor `d > 1` and an aliquot sum `a`. Among coprime complementary factors
`e` with `s (d * e) = a`, the values `s e` lie in a single residue class and
determine `e`. This is the fixed-divisor count in §2 of Pollack, Pomerance and
Thompson, [*Divisor-sum fibers*](https://arxiv.org/abs/1706.03120).
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- The divisor sum splits into the aliquot sum and the input. -/
theorem sigma_one_eq_s_add (n : ℕ) : σ 1 n = s n + n := by
  rw [s_eq_sum_properDivisors, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]

/-- The aliquot sum at a product of coprime factors. -/
theorem s_mul_of_coprime {d e : ℕ} (hde : d.Coprime e) :
    s (d * e) = σ 1 d * s e + s d * e := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hde
  simp only [sigma_one_eq_s_add] at h ⊢
  nlinarith only [h]

/-- Every integer greater than one has the proper divisor one. -/
theorem s_pos_of_one_lt {d : ℕ} (hd : 1 < d) : 0 < s d := by
  rw [s_eq_sum_properDivisors]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hd)

/-- The common divisor of the fixed factor and its aliquot sum divides the output. -/
theorem gcd_dvd_s_mul_of_coprime {d e : ℕ} (hde : d.Coprime e) :
    d.gcd (s d) ∣ s (d * e) := by
  rw [s_mul_of_coprime hde, sigma_one_eq_s_add]
  have hs := Nat.gcd_dvd_right d (s d)
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add hs (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_left hs _)

/-- At a fixed output, the aliquot sums of the complementary factors occupy one
residue class modulo the reduced coefficient of the complementary factor. -/
theorem s_modEq_of_s_mul_eq {d e f : ℕ} (hd : 1 < d) (he : d.Coprime e) (hf : d.Coprime f)
    (ha : s (d * e) = s (d * f)) :
    s e ≡ s f [MOD s d / d.gcd (s d)] := by
  have hmod {u : ℕ} (hu : d.Coprime u) : s (d * u) ≡ σ 1 d * s u [MOD s d] := by
    rw [s_mul_of_coprime hu]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have h : σ 1 d * s e ≡ σ 1 d * s f [MOD s d] := calc
    _ ≡ s (d * e) [MOD s d] := (hmod he).symm
    _ = s (d * f) := ha
    _ ≡ _ [MOD s d] := hmod hf
  simpa [sigma_one_eq_s_add, Nat.gcd_comm d (s d)] using h.cancel_left_div_gcd (s_pos_of_one_lt hd)

/-- The fixed factor, the output, and the complementary aliquot sum recover the cofactor. -/
theorem recover_coprime_cofactor {d e a : ℕ} (hd : 1 < d) (hde : d.Coprime e)
    (ha : s (d * e) = a) : (a - σ 1 d * s e) / s d = e := by
  rw [← ha, s_mul_of_coprime hde, Nat.add_sub_cancel_left, Nat.mul_comm (s d),
    Nat.mul_div_cancel _ (s_pos_of_one_lt hd)]

/-- At most `1 + S / (s d / gcd d (s d))` coprime cofactors below `E` have output `a`
and complementary aliquot sum at most `S`. Division here is natural-number division. -/
theorem card_coprime_cofactor_fiber_le {d : ℕ} (hd : 1 < d) (a E S : ℕ) :
    ((range E).filter fun e => d.Coprime e ∧ s (d * e) = a ∧ s e ≤ S).card ≤
      1 + S / (s d / d.gcd (s d)) := by
  let modulus := s d / d.gcd (s d)
  rw [add_comm 1, ← card_range (S / modulus + 1)]
  -- The remainder is fixed throughout the fibre, so the quotient determines the cofactor.
  apply card_le_card_of_injOn (fun e => s e / modulus)
  · intro e he
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_filter.mp he).2.2.2))
  · intro e he f hf hquot
    change s e / modulus = s f / modulus at hquot
    obtain ⟨hde, heout, _⟩ := (mem_filter.mp he).2
    obtain ⟨hdf, hfout, _⟩ := (mem_filter.mp hf).2
    have hout := heout.trans hfout.symm
    have hrem : s e % modulus = s f % modulus := s_modEq_of_s_mul_eq hd hde hdf hout
    have hs : s e = s f := calc
      _ = s e % modulus + modulus * (s e / modulus) := (Nat.mod_add_div _ _).symm
      _ = s f % modulus + modulus * (s f / modulus) := by rw [hrem, hquot]
      _ = s f := Nat.mod_add_div _ _
    calc
      e = (a - σ 1 d * s e) / s d := (recover_coprime_cofactor hd hde heout).symm
      _ = (a - σ 1 d * s f) / s d := by rw [hs]
      _ = f := recover_coprime_cofactor hd hdf hfout

end ErdosSwarm.Erdos955
