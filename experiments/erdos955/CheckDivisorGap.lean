import ErdosSwarm

/-! # Divisor-gap factorization and aliquot fiber bounds for Erdős problem 955 -/

namespace CheckDivisorGap

open Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example {X D n L K p : ℕ} (hn : n ∈ Ioc 0 X) (hLX : L ^ 2 ≤ X)
    (hgood : GoodFactorizationInput L K n) (hp : p.Prime) (hpL : p ≤ L)
    (hpn : p ∣ n) (hp2 : ¬p ^ 2 ∣ n)
    (hgap : ∀ b : ℕ, b ∣ n → b ≤ X.sqrt → b ≤ D) :
    ∃ d e : ℕ, n = d * e ∧ d.Coprime e ∧ p ∣ d ∧ 1 < d ∧ d ≤ D ∧
      d ≤ L * s d ∧ s e ≤ K ^ 2 * D * e.divisors.card ∧
      IsGreatest (unitaryDivisorsContaining n p X.sqrt : Set ℕ) d :=
  exists_maximal_coprime_factorization_of_divisorGap (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    hLX hp hpL hpn hp2 hgood.2 hgap

open scoped Classical in
example (X D L K a : ℕ) (hLX : L ^ 2 ≤ X) (ha : 0 < a) (U : ℝ) (hU : 0 ≤ U)
    (hdiv : ∀ e : ℕ, 0 < e → e ≤ X → (e.divisors.card : ℝ) ≤ U) :
    (((Ioc 0 X).filter fun n => GoodFactorizationInput L K n ∧
      (∀ b : ℕ, b ∣ n → b ≤ X.sqrt → b ≤ D) ∧ s n = a).card : ℝ) ≤
      D + (L : ℝ) * (K : ℝ) ^ 2 * D * U * a.divisors.card * (harmonic D : ℝ) := by
  calc
    _ = (((Ioc 0 X).filter fun n =>
      GoodFactorizationInput L K n ∧ DivisorGap X D n ∧ s n = a).card : ℝ) := by congr 2
    _ ≤ _ := by simpa only [mul_assoc] using
      card_goodFactorizationInput_divisorGap_fiber_le (K := K) (D := D) hLX ha hU hdiv

private theorem square_bound_one {n : ℕ} (hn : Squarefree n) (t : ℕ) (ht : t ^ 2 ∣ n) :
    t ≤ 1 :=
  (Nat.isUnit_iff.mp (hn t (by simpa only [pow_two] using ht))).le

private theorem gap_seven : DivisorGap 81 7 70 := by
  have check : ∀ b ∈ (70 : ℕ).divisors, b ≤ Nat.sqrt 81 → b ≤ 7 := by decide +kernel
  exact fun b hb => check b (Nat.mem_divisors.mpr ⟨hb, by decide⟩)

-- The greatest factor containing 2 is 2. Moving the full 5-power out of 35 leaves 7.
example : IsGreatest (unitaryDivisorsContaining 70 2 (Nat.sqrt 81) : Set ℕ) 2 ∧
    70 = 2 * 35 ∧ ordCompl[5] 35 = 7 ∧ s 35 ≤ 1 ^ 2 * 7 * (35 : ℕ).divisors.card := by
  obtain ⟨d, e, hde, _, _, _, _, _, hse, hmax⟩ :=
    exists_maximal_coprime_factorization_of_divisorGap (L := 2) (p := 2)
      (by decide) (by decide) (by decide) Nat.prime_two le_rfl (by decide) (by decide)
      (square_bound_one (by decide +kernel : Squarefree 70)) gap_seven
  have hm : d ∈ unitaryDivisorsContaining 70 2 (Nat.sqrt 81) := hmax.1
  rw [show unitaryDivisorsContaining 70 2 (Nat.sqrt 81) = {2} by decide +kernel] at hm
  have hd := mem_singleton.mp hm
  subst d
  have he : e = 35 := by omega
  subst e
  exact ⟨hmax, hde, by decide +kernel, hse⟩

example : ¬DivisorGap 81 6 70 :=
  fun h => (by decide : ¬7 ≤ 6) (h 7 (by decide) (by decide +kernel))

-- The square-root endpoint 6 divides 18 and is included in the gap condition.
example : DivisorGap 36 6 18 ∧ ¬DivisorGap 36 5 18 := by
  have hs : Nat.sqrt 36 = 6 := by decide +kernel
  exact ⟨hs ▸ divisorGap_sqrt 36 18, fun h => (by decide : ¬6 ≤ 5) (h 6 (by decide) hs.ge)⟩

-- The greatest factor can be all of n while D is strictly below the square root.
example : ∃ e : ℕ, 6 = 6 * e ∧ e = 1 ∧ s e = 0 ∧ s e ≤ 1 ^ 2 * 6 * e.divisors.card ∧
    IsGreatest (unitaryDivisorsContaining 6 2 (Nat.sqrt 64) : Set ℕ) 6 := by
  have hgap : DivisorGap 64 6 6 := fun _ hb _ => Nat.le_of_dvd (by decide) hb
  obtain ⟨d, e, hde, _, _, _, hdD, _, hse, hmax⟩ :=
    exists_maximal_coprime_factorization_of_divisorGap (L := 2) (p := 2)
      (by decide) (by decide) (by decide) Nat.prime_two le_rfl (by decide) (by decide)
      (square_bound_one (by decide +kernel : Squarefree 6)) hgap
  have hd : d = 6 := hdD.antisymm <|
    hmax.2 (by decide +kernel : 6 ∈ unitaryDivisorsContaining 6 2 (Nat.sqrt 64))
  subst d
  have he : e = 1 := by omega
  subst e
  exact ⟨1, hde, rfl, Erdos955.s_one, hse, hmax⟩

#print axioms exists_maximal_coprime_factorization_of_divisorGap
#print axioms card_goodFactorizationInput_divisorGap_fiber_le

end CheckDivisorGap
