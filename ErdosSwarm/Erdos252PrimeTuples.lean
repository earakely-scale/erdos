import ErdosSwarm.Erdos252Prefix
import ErdosSwarm.Erdos252StirlingConstant
import ErdosSwarm.Erdos252StirlingPrefix

/-!
# Erdős #252 under the prime `k`-tuples hypothesis

Take `D = (k!)^k` and the `k` linear forms `(D/j)·m + 1`, `j = 1, …, k`. All of them
equal one at `m = 0`, so the Formal Conjectures tuple hypothesis applies and gives
infinitely many `m` making them all prime. Along `n = D·m` the finite prefix at
`n + 1` is an integer plus the Stirling constant `C(k)` up to `O(1/n)`. Since `C(k)`
is not an integer, the prefix keeps a fixed distance from the integers, and the
finite-prefix criterion gives irrationality. The approximation is
`sigma_tail_prefix_stirling_approx`, and `prime_tuples` is the Formal Conjectures
statement for `k ≥ 4`; `prime_tuples_of_two_le` holds for every `k ≥ 2`.
-/

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma
open Finset

/-- If the finite prefix comes arbitrarily close to an integer plus a fixed
non-integer from above at arbitrarily large cutoffs, the sum is irrational. -/
theorem irrational_of_prefix_approaches_nonint {k : ℕ} (hk : 2 ≤ k) {C : ℝ}
    (hC : ∀ z : ℤ, C ≠ (z : ℝ))
    (hnear : ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N, ∃ z : ℤ,
      0 ≤ sigmaTailPrefix k (n + 1) - z - C ∧
        sigmaTailPrefix k (n + 1) - z - C ≤ ε) :
    Irrational (_root_.Erdos252.erdos_252_sum k) := by
  set f := Int.fract C with hf
  have hf0 : 0 < f := Int.fract_pos.mpr (hC ⌊C⌋)
  have hf1 : f < 1 := Int.fract_lt_one C
  set ε := min f (1 - f) / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos (lt_min hf0 (by linarith))
  have hεf : 2 * ε ≤ f := by
    rw [hε]
    linarith [min_le_left f (1 - f)]
  have hεf' : 2 * ε ≤ 1 - f := by
    rw [hε]
    linarith [min_le_right f (1 - f)]
  apply irrational_of_sigma_prefix_between hk hε0
  intro N
  obtain ⟨n, hn, z, hlo, hhi⟩ := hnear ε hε0 N
  have hCf : C = (⌊C⌋ : ℝ) + f := by rw [hf, Int.floor_add_fract]
  refine ⟨n + 1, by omega, z + ⌊C⌋, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

/-- If the finite prefix at arbitrarily large cutoffs lies within `B/(n+1)` above an
integer plus a fixed non-integer `C`, the Formal Conjectures sum is irrational. -/
theorem irrational_of_prefix_near_nonint {k : ℕ} (hk : 2 ≤ k) {C B : ℝ}
    (hC : ∀ z : ℤ, C ≠ (z : ℝ))
    (hnear : ∀ N : ℕ, ∃ n ≥ N, ∃ z : ℤ,
      0 ≤ sigmaTailPrefix k (n + 1) - z - C ∧
        sigmaTailPrefix k (n + 1) - z - C ≤ B / ((n : ℝ) + 1)) :
    Irrational (_root_.Erdos252.erdos_252_sum k) := by
  apply irrational_of_prefix_approaches_nonint hk hC
  intro ε hε N
  obtain ⟨M, hM⟩ := exists_nat_gt (B / ε)
  obtain ⟨n, hn, z, hlo, hhi⟩ := hnear (max N M)
  refine ⟨n, le_of_max_le_left hn, z, hlo, hhi.trans ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right N M).trans hn
  nlinarith [(div_lt_iff₀ hε).mp hM]

/-- On the progression `n = D(Lt+1)`, the only local obstructions to simultaneous
primality of `n/j + 1` come from primes dividing `L`. -/
theorem prime_tuple_pattern_on_progression {k D L : ℕ} (hDpos : 0 < D) (hL : 0 < L)
    (hdvd : ∀ j ∈ Icc 1 k, j ∣ D)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ L → ∀ j ∈ Icc 1 k, ¬p ∣ D / j + 1)
    (hp : ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}) :
    ∀ N : ℕ, ∃ t : ℕ, N ≤ D * (L * t + 1) ∧
      ∀ j ∈ Icc 1 k, (D * (L * t + 1) / j + 1).Prime := by
  let c (i : Fin k) := D / ((i : ℕ) + 1)
  have hmem (i : Fin k) : (i : ℕ) + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, i.isLt⟩
  have hc (i : Fin k) : 0 < c i :=
    Nat.div_pos (Nat.le_of_dvd hDpos (hdvd _ (hmem i))) (by omega)
  let a (i : Fin k) : ℕ+ := ⟨c i * L, Nat.mul_pos (hc i) hL⟩
  let b (i : Fin k) := c i + 1
  have hform (i : Fin k) (t : ℕ) : a i * t + b i = c i * (L * t + 1) + 1 := by
    change c i * L * t + (c i + 1) = _
    ring
  have hinf := hp a b fun p hprime => by
    by_cases hpL : p ∣ L
    · refine ⟨0, hprime.prime.not_dvd_finsetProd fun i _ => ?_⟩
      simpa only [mul_zero, zero_add, b, c] using hlocal p hprime hpL _ (hmem i)
    · obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_of_coprime (p - 1)
        (hprime.coprime_iff_not_dvd.mpr hpL).symm hprime.ne_zero
      have ht' : L * t ≡ p - 1 [MOD p] := ht
      have hpt : p ∣ L * t + 1 := by
        apply Nat.modEq_zero_iff_dvd.mp
        exact (ht'.add_right 1).trans (by simp [Nat.sub_add_cancel hprime.pos])
      refine ⟨t, hprime.prime.not_dvd_finsetProd fun i _ hi => hprime.not_dvd_one ?_⟩
      rw [hform] at hi
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hpt (c i))).mp hi
  intro N
  obtain ⟨t, ht, hNt⟩ := hinf.exists_gt N
  refine ⟨t, ?_, ?_⟩
  · exact hNt.le.trans ((Nat.le_mul_of_pos_left t hL).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hDpos)))
  · intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hi := ht ⟨j - 1, by omega⟩
    rw [hform] at hi
    have hj' : j - 1 + 1 = j := by omega
    simpa only [c, hj', Nat.mul_div_right_comm (hdvd j hj)] using hi

/-- The prime `k`-tuples hypothesis gives the pattern `n/j + 1`, for `1 ≤ j ≤ k`,
on multiples of any positive common multiple `D` of the denominators. -/
theorem prime_tuple_pattern_on_multiples {k D : ℕ} (hDpos : 0 < D)
    (hdvd : ∀ j ∈ Icc 1 k, j ∣ D)
    (hp : ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}) :
    ∀ N : ℕ, ∃ n ≥ N, D ∣ n ∧ ∀ j ∈ Icc 1 k, (n / j + 1).Prime := by
  intro N
  obtain ⟨t, ht, hprime⟩ := prime_tuple_pattern_on_progression hDpos Nat.one_pos
    hdvd (fun _ hp hd => (hp.not_dvd_one hd).elim) hp N
  exact ⟨_, ht, dvd_mul_right D _, hprime⟩

/-- The tuple hypothesis of Formal Conjectures yields arbitrarily large multiples
`n` of `(k!)^k` with `n/j + 1` prime for every `j = 1, …, k`. -/
theorem stirling_pattern_of_prime_tuples {k : ℕ}
    (hp : ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}) :
    ∀ N : ℕ, ∃ n ≥ N, (k !) ^ k ∣ n ∧ ∀ j ∈ Icc 1 k, (n / j + 1).Prime := by
  apply prime_tuple_pattern_on_multiples (by positivity) _ hp
  intro j hj
  obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
  exact (Nat.dvd_factorial hj1 hjk).trans (dvd_pow_self _ (by omega))

/-- The conditional `prime_tuples` variant, given the approximation of the finite prefix
by an integer plus `C(k)` along the prime pattern. -/
theorem prime_tuples_of_stirling_approx {k : ℕ} (hk : 2 ≤ k)
    (happrox : ∃ B : ℝ, ∀ n ≥ k ^ 2, (k !) ^ k ∣ n → (∀ j ∈ Icc 1 k, (n / j + 1).Prime) →
      ∃ z : ℤ, 0 ≤ sigmaTailPrefix k (n + 1) - z - (sigmaStirlingConstant k : ℝ) ∧
        sigmaTailPrefix k (n + 1) - z - (sigmaStirlingConstant k : ℝ) ≤ B / ((n : ℝ) + 1))
    (hp : ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime}) :
    Irrational (_root_.Erdos252.erdos_252_sum k) := by
  obtain ⟨B, hB⟩ := happrox
  refine irrational_of_prefix_near_nonint hk (C := (sigmaStirlingConstant k : ℝ)) (B := B)
    (fun z h => sigmaStirlingConstant_ne_int hk z (by exact_mod_cast h)) ?_
  intro N
  obtain ⟨n, hn, hD, hprime⟩ := stirling_pattern_of_prime_tuples hp (max N (k ^ 2))
  exact ⟨n, le_of_max_le_left hn, hB n (le_of_max_le_right hn) hD hprime⟩

/-- Under the prime `k`-tuples hypothesis of Formal Conjectures, the sum is irrational
for every `k ≥ 2`. -/
theorem prime_tuples_of_two_le {k : ℕ} (hk : 2 ≤ k) (hp : ∀ (a : Fin k → ℕ+)
    (b : Fin k → ℕ), (∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime}) :
    Irrational (_root_.Erdos252.erdos_252_sum k) := by
  obtain ⟨B, -, hB⟩ := sigma_tail_prefix_stirling_approx hk
  exact prime_tuples_of_stirling_approx hk ⟨B, fun n hn => hB n hn⟩ hp

/-- Erdős #252, the conditional `prime_tuples` variant of Formal Conjectures: under the
prime `k`-tuples hypothesis the sum is irrational for every `k ≥ 4`. -/
theorem prime_tuples {k : ℕ} (hk : 4 ≤ k) (hp : ∀ (a : Fin k → ℕ+)
    (b : Fin k → ℕ), (∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime}) :
    Irrational (_root_.Erdos252.erdos_252_sum k) :=
  prime_tuples_of_two_le (by omega) hp

end ErdosSwarm.Erdos252
