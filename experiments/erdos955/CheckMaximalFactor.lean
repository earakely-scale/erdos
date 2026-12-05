import ErdosSwarm

/-! # Root-import checks for the maximal coprime factorization in Erdős problem 955 -/

namespace CheckMaximalFactor

open Finset Filter ErdosSwarm.Erdos955
open Erdos955 (s)

open scoped Classical in
example {η : ℝ} (hη : 0 < η) :
    ∃ L ≥ 2, ∃ K ≥ 1, ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n =>
        ¬((∃ p : ℕ, p.Prime ∧ p ≤ L ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) ∧
          ∀ t : ℕ, t ^ 2 ∣ n → t ≤ K)).card : ℝ) < η * X := by
  obtain ⟨L, hL, K, hK, h⟩ := exists_cutoffs_card_not_goodFactorizationInput_lt hη
  refine ⟨L, hL, K, hK, h.mono fun X hX => ?_⟩
  calc
    _ = (((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card : ℝ) := by
      congr 2
      exact filter_congr (fun _ _ => Iff.rfl)
    _ < _ := hX

example {X n L K : ℕ} (hn : n ∈ Ioc 0 X) (hLX : L ^ 2 ≤ X)
    (hgood : GoodFactorizationInput L K n) :
    ∃ p d e : ℕ, p.Prime ∧ p ≤ L ∧ p ∣ n ∧ ¬p ^ 2 ∣ n ∧
      n = d * e ∧ d.Coprime e ∧ p ∣ d ∧ 1 < d ∧ (d : ℝ) ≤ Real.sqrt X ∧
      d ≤ L * s d ∧ (s e : ℝ) ≤ (K : ℝ) ^ 2 * Real.sqrt X * e.divisors.card ∧
      ∀ d' e' : ℕ, n = d' * e' → d'.Coprime e' → p ∣ d' → d' ≤ X.sqrt → d' ≤ d := by
  obtain ⟨⟨p, hp, hpL, hpn, hp2⟩, hsquares⟩ := hgood
  obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
  obtain ⟨d, e, hde, hcop, hpd, hd, hdX, hsd, hse, hmax⟩ :=
    exists_maximal_coprime_factorization hn0 hnX hLX hp hpL hpn hp2 hsquares
  refine ⟨p, d, e, hp, hpL, hpn, hp2, hde, hcop, hpd, hd,
    (Nat.cast_le.mpr hdX).trans Real.nat_sqrt_le_real_sqrt, hsd, hse, ?_⟩
  intro d' e' hde' hcop' hpd' hd'X
  exact hmax.2 ((mem_unitaryDivisorsContaining hn0.ne').mpr ⟨hpd', hd'X, e', hde', hcop'⟩)

-- The bases 4 and 6 account for 16, 32 and 36. The base 5 accounts for 25.
example : largeSquareInputs 36 3 = {16, 25, 32, 36} := by decide +kernel

private theorem square_bound {n X K : ℕ} (hn : n ∈ Ioc 0 X) (h : n ∉ largeSquareInputs X K)
    (t : ℕ) (ht : t ^ 2 ∣ n) : t ≤ K := by
  by_contra! hKt
  exact h (mem_largeSquareInputs.mpr ⟨hn, t, hKt, ht⟩)

-- At 54 the divisor 6 and its complement 9 share the prime 3.
-- The greatest eligible divisor is 2 and its complement contains the whole power 3³.
example : (s 27 : ℝ) ≤ (3 : ℝ) ^ 2 * Real.sqrt 54 * (27 : ℕ).divisors.card := by
  have hs := square_bound (by decide : 54 ∈ Ioc 0 54) (by decide +kernel : 54 ∉ largeSquareInputs 54 3)
  obtain ⟨d, e, hde, _, _, _, _, _, hse, hmax⟩ := exists_maximal_coprime_factorization
    (X := 54) (n := 54) (L := 2) (p := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hs
  have hset : unitaryDivisorsContaining 54 2 (Nat.sqrt 54) = {2} := by decide +kernel
  have hd : d = 2 := by
    have hmem : d ∈ unitaryDivisorsContaining 54 2 (Nat.sqrt 54) := hmax.1
    rw [hset] at hmem
    exact mem_singleton.mp hmem
  rw [hd] at hde
  have he : e = 27 := by omega
  simpa only [he, Nat.cast_ofNat] using hse

-- At X = 36 the inclusive cutoff admits 6 itself. Its complement has aliquot sum zero.
example : ∃ d e : ℕ, d = 6 ∧ e = 1 ∧ s e = 0 ∧ IsGreatest
    (unitaryDivisorsContaining 6 2 (Nat.sqrt 36) : Set ℕ) d := by
  have hs := square_bound (by decide : 6 ∈ Ioc 0 36) (by decide +kernel : 6 ∉ largeSquareInputs 36 1)
  obtain ⟨d, e, hde, _, _, _, hdX, _, _, hmax⟩ := exists_maximal_coprime_factorization
    (X := 36) (n := 6) (L := 2) (p := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hs
  have h6 : 6 ≤ d := hmax.2 (by decide +kernel : 6 ∈ unitaryDivisorsContaining 6 2 (Nat.sqrt 36))
  have hd : d = 6 := le_antisymm (hdX.trans_eq (by decide +kernel : Nat.sqrt 36 = 6)) h6
  rw [hd] at hde
  have he : e = 1 := by omega
  exact ⟨d, e, hd, he, he ▸ Erdos955.s_one, hmax⟩

#print axioms mem_largeSquareInputs
#print axioms card_largeSquareInputs_le
#print axioms partialDensity_eq_filter
#print axioms exists_cutoffs_card_not_goodFactorizationInput_lt
#print axioms mem_unitaryDivisorsContaining
#print axioms exists_maximal_coprime_factorization

end CheckMaximalFactor
