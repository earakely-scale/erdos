import ErdosSwarm.Erdos5LocalRoots
import ErdosSwarm.Erdos5PrimePairSieve

/-!
# Erdős #5: a finite weighted square bounds the inclusive prime-pair count

Step 3 of the plan in #5 thread entry 22078. Let `P = oddPrimorial R` be the product of the odd
primes `p ≤ R` and `D = sieveSupport R z` the divisors `i ∣ P` with `i ≤ z`. For every real
`λ : ℕ → ℝ` with `λ 1 = 1` and `|λ i| ≤ i` on `D` (`primePairCount_le_weightedSquare`):

`primePairCount X h ≤ R + (X + 1) ∑_{i ∈ D} ∑_{j ∈ D} λ_i λ_j ρ_h([i, j]) / [i, j] + z⁶`,

where `primePairCount X h` counts `p ≤ X` (inclusive, `p + h` may exceed `X`) with `p` and `p + h`
prime, `ρ_h = rootCount h` and `[i, j] = Nat.lcm i j`.

Proof. Put `S(n) = ∑_{i ∈ D, i ∣ n(n+h)} λ_i`. If `n > R` and `n`, `n + h` are prime, a prime factor
of `i ∈ D` is at most `R` and divides `n` or `n + h`, which is impossible; so only `i = 1`
contributes and `S(n) = 1` (`sum_support_eq_one`). Hence the count is at most `R` (the pairs with
`p ≤ R`) plus `∑_{n ≤ X} S(n)²` (`primePairCount_le_add_sum_sq`). Expanding the square with
`i ∣ m ∧ j ∣ m ↔ [i, j] ∣ m` gives `∑_{i,j} λ_i λ_j · pairCount h [i, j] (X + 1)`
(`sum_sq_eq_sum_sum_pairCount`). The accepted prefix estimate `abs_pairCount_sub_le`
(t-39e0cd01b4) replaces each `pairCount` by `(X + 1) ρ_h([i, j]) / [i, j]` with error at most
`ρ_h([i, j]) ≤ [i, j] ≤ z²`. With `|λ_i λ_j| ≤ z²` and at most `z²` ordered pairs, the total error is
at most `z⁶`.

Hypotheses: `1 ≤ z` (so that `1 ∈ D`); no condition on `R`, `X` or `h`. Nothing analytic is used.
-/

open Finset

namespace ErdosSwarm.Erdos5

/-- The product of the odd primes `p ≤ R`. -/
def oddPrimorial (R : ℕ) : ℕ :=
  ∏ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p), p

/-- The sieve support: the divisors `i` of `oddPrimorial R` with `i ≤ z`. -/
def sieveSupport (R z : ℕ) : Finset ℕ :=
  (oddPrimorial R).divisors.filter (· ≤ z)

theorem oddPrimorial_ne_zero (R : ℕ) : oddPrimorial R ≠ 0 := by
  unfold oddPrimorial
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact (mem_filter.1 hp).2.1.ne_zero

/-- A prime factor of `oddPrimorial R` is at most `R`. -/
theorem le_of_prime_dvd_oddPrimorial {R q : ℕ} (hq : q.Prime) (hd : q ∣ oddPrimorial R) :
    q ≤ R := by
  unfold oddPrimorial at hd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
  obtain ⟨hpR, hpP, -⟩ := mem_filter.1 hp
  rw [(Nat.prime_dvd_prime_iff_eq hq hpP).1 hqp]
  exact Nat.lt_succ_iff.1 (mem_range.1 hpR)

theorem pos_of_mem_sieveSupport {R z i : ℕ} (hi : i ∈ sieveSupport R z) : 0 < i :=
  Nat.pos_of_mem_divisors (mem_filter.1 hi).1

theorem le_of_mem_sieveSupport {R z i : ℕ} (hi : i ∈ sieveSupport R z) : i ≤ z :=
  (mem_filter.1 hi).2

theorem one_mem_sieveSupport {R z : ℕ} (hz : 1 ≤ z) : 1 ∈ sieveSupport R z :=
  mem_filter.2 ⟨Nat.one_mem_divisors.2 (oddPrimorial_ne_zero R), hz⟩

theorem card_sieveSupport_le (R z : ℕ) : (sieveSupport R z).card ≤ z := by
  have hsub : sieveSupport R z ⊆ Icc 1 z := fun i hi =>
    mem_Icc.2 ⟨pos_of_mem_sieveSupport hi, le_of_mem_sieveSupport hi⟩
  simpa using card_le_card hsub

theorem rootCount_le (h d : ℕ) : rootCount h d ≤ d := by
  unfold rootCount
  exact (card_filter_le _ _).trans (card_range d).le

/-- If `n > R` and `n`, `n + h` are prime, the only `i ∈ D` dividing `n (n + h)` is `1`. -/
theorem eq_one_of_mem_sieveSupport_of_dvd {R z n h i : ℕ} (hRn : R < n) (hn : n.Prime)
    (hnh : (n + h).Prime) (hi : i ∈ sieveSupport R z) (hdvd : i ∣ n * (n + h)) : i = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqi⟩ := Nat.exists_prime_and_dvd hne
  have hqP : q ∣ oddPrimorial R := hqi.trans (Nat.dvd_of_mem_divisors (mem_filter.1 hi).1)
  have hqR := le_of_prime_dvd_oddPrimorial hq hqP
  rcases (Nat.Prime.dvd_mul hq).1 (hqi.trans hdvd) with h1 | h1
  · rw [(Nat.prime_dvd_prime_iff_eq hq hn).1 h1] at hqR
    omega
  · rw [(Nat.prime_dvd_prime_iff_eq hq hnh).1 h1] at hqR
    omega

/-- The weighted divisor sum `S(n) = ∑_{i ∈ D, i ∣ n(n+h)} λ_i` equals `1` at a prime pair
`(n, n + h)` with `n > R`. -/
theorem sum_support_eq_one {R z n h : ℕ} (hz : 1 ≤ z) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1)
    (hRn : R < n) (hn : n.Prime) (hnh : (n + h).Prime) :
    ∑ i ∈ (sieveSupport R z).filter (· ∣ n * (n + h)), lam i = 1 := by
  have hset : (sieveSupport R z).filter (· ∣ n * (n + h)) = {1} := by
    ext i
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hi, hd⟩
      exact eq_one_of_mem_sieveSupport_of_dvd hRn hn hnh hi hd
    · rintro rfl
      exact ⟨one_mem_sieveSupport hz, one_dvd _⟩
  rw [hset, sum_singleton, hlam1]

/-- **Counting step.** The inclusive prime-pair count is at most `R + ∑_{n ≤ X} S(n)²`. -/
theorem primePairCount_le_add_sum_sq {R z : ℕ} (X h : ℕ) (hz : 1 ≤ z) (lam : ℕ → ℝ)
    (hlam1 : lam 1 = 1) :
    (primePairCount X h : ℝ) ≤
      R + ∑ n ∈ range (X + 1),
        (∑ i ∈ (sieveSupport R z).filter (· ∣ n * (n + h)), lam i) ^ 2 := by
  set F := (range (X + 1)).filter fun p => p.Prime ∧ (p + h).Prime with hF
  have hcard : primePairCount X h = (F.filter (· ≤ R)).card + (F.filter fun p => ¬ p ≤ R).card :=
    (card_filter_add_card_filter_not _).symm
  have hsmall : (F.filter (· ≤ R)).card ≤ R := by
    have hsub : F.filter (· ≤ R) ⊆ Icc 1 R := by
      intro p hp
      obtain ⟨hpF, hpR⟩ := mem_filter.1 hp
      exact mem_Icc.2 ⟨(mem_filter.1 hpF).2.1.one_lt.le, hpR⟩
    simpa using card_le_card hsub
  have hlarge : ((F.filter fun p => ¬ p ≤ R).card : ℝ) ≤
      ∑ n ∈ range (X + 1), (∑ i ∈ (sieveSupport R z).filter (· ∣ n * (n + h)), lam i) ^ 2 := by
    have heq : ((F.filter fun p => ¬ p ≤ R).card : ℝ) =
        ∑ n ∈ F.filter (fun p => ¬ p ≤ R),
          (∑ i ∈ (sieveSupport R z).filter (· ∣ n * (n + h)), lam i) ^ 2 := by
      rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hnF, hnR⟩ := mem_filter.1 hn
      obtain ⟨-, hnP, hnhP⟩ := mem_filter.1 hnF
      rw [sum_support_eq_one hz lam hlam1 (not_le.1 hnR) hnP hnhP, one_pow]
    rw [heq]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    exact (filter_subset _ _).trans (filter_subset _ _)
  rw [hcard, Nat.cast_add]
  have : ((F.filter (· ≤ R)).card : ℝ) ≤ R := by exact_mod_cast hsmall
  linarith

/-- **Expanding the square.** `∑_{n ≤ X} S(n)² = ∑_{i,j ∈ D} λ_i λ_j · #{n ≤ X : [i,j] ∣ n(n+h)}`. -/
theorem sum_sq_eq_sum_sum_pairCount (R z X h : ℕ) (lam : ℕ → ℝ) :
    ∑ n ∈ range (X + 1), (∑ i ∈ (sieveSupport R z).filter (· ∣ n * (n + h)), lam i) ^ 2 =
      ∑ i ∈ sieveSupport R z, ∑ j ∈ sieveSupport R z,
        lam i * lam j * (pairCount h (Nat.lcm i j) (X + 1) : ℝ) := by
  have hn : ∀ n, (∑ i ∈ (sieveSupport R z).filter (· ∣ n * (n + h)), lam i) ^ 2 =
      ∑ i ∈ sieveSupport R z, ∑ j ∈ sieveSupport R z,
        if Nat.lcm i j ∣ n * (n + h) then lam i * lam j else 0 := by
    intro n
    rw [sum_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Nat.lcm_dvd_iff]
    by_cases hi : i ∣ n * (n + h) <;> by_cases hj : j ∣ n * (n + h) <;> simp [hi, hj]
  simp_rw [hn]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, pairCount, mul_comm]

/-- **Finite weighted square.** Let `P` be the product of the odd primes `p ≤ R` and
`D = {i ∣ P : i ≤ z}` with `z ≥ 1`. For every `λ : ℕ → ℝ` with `λ 1 = 1` and `|λ i| ≤ i` on `D`,
the number of `p ≤ X` with `p`, `p + h` both prime is at most
`R + (X + 1) ∑_{i,j ∈ D} λ_i λ_j ρ_h([i,j]) / [i,j] + z⁶`. -/
theorem primePairCount_le_weightedSquare (R z X h : ℕ) (hz : 1 ≤ z) (lam : ℕ → ℝ)
    (hlam1 : lam 1 = 1) (hlam : ∀ i ∈ sieveSupport R z, |lam i| ≤ i) :
    (primePairCount X h : ℝ) ≤
      R + ((X : ℝ) + 1) * ∑ i ∈ sieveSupport R z, ∑ j ∈ sieveSupport R z,
          lam i * lam j * (rootCount h (Nat.lcm i j) : ℝ) / (Nat.lcm i j : ℝ) +
        (z : ℝ) ^ 6 := by
  set D := sieveSupport R z with hD
  have h1 := primePairCount_le_add_sum_sq (R := R) (z := z) X h hz lam hlam1
  rw [sum_sq_eq_sum_sum_pairCount] at h1
  -- each term splits as main term plus an error of size at most `z⁴`
  have hterm : ∀ i ∈ D, ∀ j ∈ D,
      lam i * lam j * (pairCount h (Nat.lcm i j) (X + 1) : ℝ) ≤
        ((X : ℝ) + 1) * (lam i * lam j * (rootCount h (Nat.lcm i j) : ℝ) / (Nat.lcm i j : ℝ)) +
          (z : ℝ) ^ 4 := by
    intro i hi j hj
    have hi0 := pos_of_mem_sieveSupport hi
    have hj0 := pos_of_mem_sieveSupport hj
    have hiz : (i : ℝ) ≤ z := by exact_mod_cast le_of_mem_sieveSupport hi
    have hjz : (j : ℝ) ≤ z := by exact_mod_cast le_of_mem_sieveSupport hj
    have hl0 : 0 < Nat.lcm i j := Nat.lcm_pos hi0 hj0
    have herr := abs_pairCount_sub_le (h := h) hl0 (X + 1)
    have hρ : (rootCount h (Nat.lcm i j) : ℝ) ≤ (i : ℝ) * j := by
      have h2 : Nat.lcm i j ≤ i * j := Nat.le_of_dvd (Nat.mul_pos hi0 hj0) (Nat.lcm_dvd_mul i j)
      exact_mod_cast (rootCount_le h _).trans h2
    set E := (pairCount h (Nat.lcm i j) (X + 1) : ℝ) -
      ((X + 1 : ℕ) : ℝ) * rootCount h (Nat.lcm i j) / (Nat.lcm i j : ℝ) with hE
    have hsplit : lam i * lam j * (pairCount h (Nat.lcm i j) (X + 1) : ℝ) =
        ((X : ℝ) + 1) * (lam i * lam j * (rootCount h (Nat.lcm i j) : ℝ) / (Nat.lcm i j : ℝ)) +
          lam i * lam j * E := by
      rw [hE]; push_cast; ring
    rw [hsplit]
    have hbound : lam i * lam j * E ≤ (z : ℝ) ^ 4 := by
      have habs : |lam i * lam j * E| ≤ (z : ℝ) ^ 4 := by
        rw [abs_mul, abs_mul]
        have hli := hlam i hi
        have hlj := hlam j hj
        have hEb : |E| ≤ (z : ℝ) * z := (herr.trans hρ).trans (mul_le_mul hiz hjz
          (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        calc |lam i| * |lam j| * |E| ≤ (z : ℝ) * z * (z * z) := by
              gcongr
              · exact hli.trans hiz
              · exact hlj.trans hjz
          _ = (z : ℝ) ^ 4 := by ring
      exact (le_abs_self _).trans habs
    linarith
  have hsum := sum_le_sum fun i hi => sum_le_sum fun j hj => hterm i hi j hj
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  simp_rw [← mul_sum] at hsum
  have hcard : ((D.card : ℝ) * (D.card * (z : ℝ) ^ 4)) ≤ (z : ℝ) ^ 6 := by
    have hc : (D.card : ℝ) ≤ z := by exact_mod_cast card_sieveSupport_le R z
    have hc0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    calc (D.card : ℝ) * (D.card * (z : ℝ) ^ 4) ≤ z * (z * (z : ℝ) ^ 4) := by gcongr
      _ = (z : ℝ) ^ 6 := by ring
  linarith

end ErdosSwarm.Erdos5
