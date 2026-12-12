import ErdosSwarm.Erdos316Divisors
import ErdosSwarm.Erdos316Generalized

/-!
# Sándor's sets with prescribed denominators (Erdős problem 316)

The accepted `exists_divisor_set` gives, for `n ≥ 1`, a set `B` of divisors of some `N > 0`,
none equal to `0` or `1`, with `∑_{k ∈ B} 1/k = n - 1/N`. Fix `D ≥ 1` and `K`, and put
`s = D (K + 1)`. Applying it at `s n` and multiplying every denominator by `s` (and `N` by `s`)
gives a set `A = s B` with `∑_{a ∈ A} 1/a = n - 1/(s N)`. Every `a ∈ A` is a multiple of `D`,
and `a ≥ 2 s > K` because `B` avoids `0` and `1` (`exists_divisor_set_dvd_gt`).

For `n ≥ 2` the total `n - 1/M` lies in `(n - n/M, n)`, so the accepted `exists_part_one_le`
turns `A` into a counterexample to Erdős's question whose denominators are all multiples of `D`
and all exceed `K` (`exists_counterexample_dvd_gt`).
-/

namespace ErdosSwarm.Erdos316

open Finset

/-- Sándor's sets inside `Dℤ`, beyond `K`: for `n ≥ 1` and `D ≥ 1` there are `M > 0` and a
nonempty set `A` of divisors of `M`, each a multiple of `D` and larger than `K`, with
`∑_{a ∈ A} 1/a = n - 1/M`. -/
theorem exists_divisor_set_dvd_gt (n D K : ℕ) (hn : 1 ≤ n) (hD : 1 ≤ D) :
    ∃ M : ℕ, 0 < M ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      (∀ a ∈ A, a ∣ M ∧ D ∣ a ∧ K < a) ∧ ∑ a ∈ A, (1 / a : ℚ) = n - 1 / M := by
  have hs0 : 0 < D * (K + 1) := Nat.mul_pos hD (Nat.succ_pos K)
  obtain ⟨N, hN, B, hBne, hB0, hB1, hBdvd, hBsum⟩ :=
    exists_divisor_set (D * (K + 1) * n) (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hs0.ne' (by omega)))
  have hinj : Function.Injective (fun k : ℕ => k * (D * (K + 1))) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hs0 h
  have hk2 : ∀ k ∈ B, 2 ≤ k := by
    intro k hk
    have h0 : k ≠ 0 := fun h => hB0 (h ▸ hk)
    have h1 : k ≠ 1 := fun h => hB1 (h ▸ hk)
    omega
  refine ⟨N * (D * (K + 1)), Nat.mul_pos hN hs0, B.map ⟨_, hinj⟩, hBne.map, ?_, ?_, ?_, ?_⟩
  · simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro k hk h
    have := hk2 k hk
    have : 2 * 1 ≤ k * (D * (K + 1)) := Nat.mul_le_mul this hs0
    omega
  · simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro k hk h
    have := hk2 k hk
    have : 2 * 1 ≤ k * (D * (K + 1)) := Nat.mul_le_mul this hs0
    omega
  · simp only [mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp]
    rintro a k hk rfl
    refine ⟨Nat.mul_dvd_mul_right (hBdvd k hk) _, Dvd.dvd.mul_left (Dvd.intro _ rfl) k, ?_⟩
    have h1 : K + 1 ≤ D * (K + 1) := Nat.le_mul_of_pos_left (K + 1) hD
    have h2 : 2 * (D * (K + 1)) ≤ k * (D * (K + 1)) := Nat.mul_le_mul_right _ (hk2 k hk)
    omega
  · rw [sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_mul]
    have hsq : ((D * (K + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hsplit : ∑ k ∈ B, (1 / ((k : ℚ) * ((D : ℚ) * ((K : ℚ) + 1)))) =
        (∑ k ∈ B, (1 / (k : ℚ))) / ((D : ℚ) * ((K : ℚ) + 1)) := by
      rw [sum_div]
      exact sum_congr rfl fun k _ => by rw [div_div]
    push_cast at hBsum hsq ⊢
    rw [hsplit, hBsum]
    field_simp

/-- Sándor's counterexamples inside `Dℤ`, beyond `K`: for `n ≥ 2` and `D ≥ 1` there is a
nonempty set `A` of multiples of `D`, all larger than `K`, with `∑_{a ∈ A} 1/a < n`, such that
every partition of `A` into at most `n` parts has a part with reciprocal sum at least one. -/
theorem exists_counterexample_dvd_gt (n D K : ℕ) (hn : 2 ≤ n) (hD : 1 ≤ D) :
    ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ (∀ a ∈ A, D ∣ a ∧ K < a) ∧
      ∑ k ∈ A, (1 / k : ℚ) < n ∧ ∀ P : Finpartition A,
      P.parts.card ≤ n → ∃ p ∈ P.parts, 1 ≤ ∑ k ∈ p, (1 / k : ℚ) := by
  obtain ⟨M, hM, A, hne, h0, h1, hA, hsum⟩ := exists_divisor_set_dvd_gt n D K (by omega) hD
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hpos : (0 : ℚ) < 1 / M := one_div_pos.mpr hMq
  refine ⟨A, hne, h0, h1, fun a ha => (hA a ha).2, ?_, ?_⟩
  · rw [hsum]
    linarith
  · intro P hP
    refine exists_part_one_le hM h0 (fun a ha => (hA a ha).1) ?_ P hP
    rw [hsum]
    have hn' : (1 : ℚ) < n := by exact_mod_cast hn
    have : (1 : ℚ) / M < n / M := div_lt_div_of_pos_right hn' hMq
    linarith

end ErdosSwarm.Erdos316
