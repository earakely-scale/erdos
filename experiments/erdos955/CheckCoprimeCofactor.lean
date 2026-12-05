import ErdosSwarm

/-! # Fixed-divisor fibre counts for the aliquot sum -/

namespace CheckCoprimeCofactor

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped ArithmeticFunction.sigma

example {d e : ℕ} (h : d.Coprime e) :
    s (d * e) = σ 1 d * s e + s d * e := s_mul_of_coprime h

example {d e a : ℕ} (h : d.Coprime e) (he : s (d * e) = a) :
    d.gcd (s d) ∣ a := he ▸ gcd_dvd_s_mul_of_coprime h

example {d e f : ℕ} (hd : 1 < d) (he : d.Coprime e) (hf : d.Coprime f)
    (h : s (d * e) = s (d * f)) :
    s e ≡ s f [MOD s d / d.gcd (s d)] := s_modEq_of_s_mul_eq hd he hf h

example {d : ℕ} (hd : 1 < d) :
    Nat.Coprime (σ 1 d / d.gcd (s d)) (s d / d.gcd (s d)) := by
  have h : (σ 1 d).gcd (s d) = d.gcd (s d) := by simp [sigma_one_eq_s_add]
  rw [← h]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (s_pos_of_one_lt hd))

example {d e a : ℕ} (hd : 1 < d) (he : d.Coprime e) (ha : s (d * e) = a) :
    (a - σ 1 d * s e) / s d = e := recover_coprime_cofactor hd he ha

example {d : ℕ} (hd : 1 < d) (a E S : ℕ) :
    ((range E).filter fun e => d.Coprime e ∧ s (d * e) = a ∧ s e ≤ S).card ≤
      1 + S / (s d / d.gcd (s d)) := card_coprime_cofactor_fiber_le hd a E S

example (d a S : ℕ) :
    ((range 0).filter fun e => d.Coprime e ∧ s (d * e) = a ∧ s e ≤ S) = ∅ := by simp

-- At divisor 12 the reduced modulus is 4. Both complementary sums are 1 modulo 4.
example : Nat.gcd 12 (s 12) = 4 ∧ s 12 / Nat.gcd 12 (s 12) = 4 ∧
    s 55 = 17 ∧ s 83 = 1 := by decide +kernel

example : ((range 84).filter fun e => Nat.Coprime 12 e ∧ s (12 * e) = 1356 ∧ s e ≤ 17) =
    {55, 83} := by decide +kernel

example : ((range 83).filter fun e => Nat.Coprime 12 e ∧ s (12 * e) = 1356 ∧ s e ≤ 17) =
    {55} := by decide +kernel

example : ((range 84).filter fun e => Nat.Coprime 12 e ∧ s (12 * e) = 1356 ∧ s e ≤ 16) =
    {83} := by decide +kernel

-- Both cofactors give output 394. Their aliquot sums, 6 and 1, agree modulo 5.
example : s 14 = 10 ∧ Nat.gcd 14 (s 14) = 2 ∧ s 25 = 6 ∧ s 37 = 1 := by decide +kernel

example : s 25 ≡ s 37 [MOD 5] := by
  rw [← (show s 14 / Nat.gcd 14 (s 14) = 5 by decide +kernel)]
  exact s_modEq_of_s_mul_eq (by decide : 1 < 14) (by decide) (by decide) (by decide +kernel)

-- The bound two is attained at the inclusive aliquot cutoff 6 and the strict cofactor cutoff 38.
example : 1 + 6 / (s 14 / Nat.gcd 14 (s 14)) = 2 := by decide +kernel

example : ((range 38).filter fun e => Nat.Coprime 14 e ∧ s (14 * e) = 394 ∧ s e ≤ 6) =
    {25, 37} := by decide +kernel

example : ((range 37).filter fun e => Nat.Coprime 14 e ∧ s (14 * e) = 394 ∧ s e ≤ 6) =
    {25} := by decide +kernel

example : ((range 38).filter fun e => Nat.Coprime 14 e ∧ s (14 * e) = 394 ∧ s e ≤ 5) =
    {37} := by decide +kernel

#print axioms s_mul_of_coprime
#print axioms gcd_dvd_s_mul_of_coprime
#print axioms s_modEq_of_s_mul_eq
#print axioms recover_coprime_cofactor
#print axioms card_coprime_cofactor_fiber_le

end CheckCoprimeCofactor
