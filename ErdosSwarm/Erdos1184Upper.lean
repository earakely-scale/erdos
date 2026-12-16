import FormalConjectures.ErdosProblems.«1184»

/-!
# Erdős #1184: the upper bound `f(n,k) < k(α - 1) + k / log k` for `n ≤ k^α - k`

This is Erdős's Theorem 3 in [Er76e], `Erdos1184.erdos_1184.variants.upper`, for every real `α`.

For `1 ≤ i ≤ k` with `P(n+i) > k`, the primes `P(n+i)` are distinct, since two of
`n+1, …, n+k` differ by less than `k`. Each one divides `C(n+k,k)`: it divides
`(n+1)⋯(n+k) = k! · C(n+k,k)` and not `k!`. Hence `(k+1)^f ≤ C(n+k,k) ≤ (n+k)^k / k!`.
With `n + k ≤ k^α` and `k^k / k! ≤ e^k` this gives `k^f · k^k < k^{αk} · e^k`, and taking
logarithms gives the bound. The case `2 ≤ α` alone is `ErdosSwarm.Erdos1184.upper_of_two_le`.
-/

open Erdos1184 Finset

namespace ErdosSwarm.Erdos1184

/-- The primes `P(n+i) > k` divide `C(n+k,k)` and are distinct, so `(k+1)^f(n,k) ≤ C(n+k,k)`. -/
theorem succ_pow_f_le_choose (n k : ℕ) : (k + 1) ^ f n k ≤ (n + k).choose k := by
  classical
  set S := (Icc 1 k).filter fun i => k < (n + i).maxPrimeFac with hS
  set g : ℕ → ℕ := fun i => (n + i).maxPrimeFac with hg
  have hmem : ∀ i ∈ S, 1 ≤ i ∧ i ≤ k ∧ k < g i := by
    intro i hi
    simp only [hS, mem_filter, mem_Icc] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  have hprime : ∀ i ∈ S, (g i).Prime := by
    intro i hi
    obtain ⟨h1, hik, hk⟩ := hmem i hi
    apply Nat.prime_maxPrimeFac_of_one_lt
    by_contra hle
    have : n + i = 1 := by omega
    have h : k < (n + i).maxPrimeFac := hk
    rw [this, Nat.maxPrimeFac_one] at h
    omega
  have hdvd : ∀ i ∈ S, g i ∣ n + i := fun i _ => Nat.maxPrimeFac_dvd
  have hinj : Set.InjOn g S := by
    intro i hi j hj hij
    obtain ⟨-, hik, hki⟩ := hmem i hi
    obtain ⟨-, hjk, -⟩ := hmem j hj
    have hi0 : (n + i) % g i = 0 := Nat.mod_eq_zero_of_dvd (hdvd i hi)
    have hj0 : (n + j) % g i = 0 := by
      rw [hij]; exact Nat.mod_eq_zero_of_dvd (hdvd j hj)
    have hmod : n + i ≡ n + j [MOD g i] := by
      unfold Nat.ModEq; rw [hi0, hj0]
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' n hmod) (by omega) (by omega)
  have hprod : ∏ j ∈ range k, (n + 1 + j) = k.factorial * (n + k).choose k := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
  have hchoose : ∀ i ∈ S, g i ∣ (n + k).choose k := by
    intro i hi
    obtain ⟨h1, hik, hki⟩ := hmem i hi
    have hmemr : i - 1 ∈ range k := mem_range.2 (by omega)
    have h1 : n + i ∣ ∏ j ∈ range k, (n + 1 + j) := by
      have := dvd_prod_of_mem (fun j => n + 1 + j) hmemr
      simpa [show n + 1 + (i - 1) = n + i by omega] using this
    rw [hprod] at h1
    rcases (Nat.Prime.dvd_mul (hprime i hi)).1 ((hdvd i hi).trans h1) with h | h
    · exact absurd ((Nat.Prime.dvd_factorial (hprime i hi)).1 h) (by omega)
    · exact h
  have hcard : (S.image g).card = f n k := by
    rw [card_image_of_injOn hinj]; rfl
  have hpow : (k + 1) ^ (S.image g).card ≤ ∏ p ∈ S.image g, p := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    exact (hmem i hi).2.2
  have hdiv : ∏ p ∈ S.image g, p ∣ (n + k).choose k := by
    apply Finset.prod_primes_dvd
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      exact (hprime i hi).prime
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      exact hchoose i hi
  rw [← hcard]
  exact hpow.trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdiv)

/-- Erdős [Er76e, Theorem 3]: for `k ≥ 2` and `n ≤ k^α - k`, `f(n,k) < k(α-1) + k / log k`. -/
theorem upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k) (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :
    (f n k : ℝ) < k * (α - 1) + k / Real.log k := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk1
  have hlog : 0 < Real.log k := Real.log_pos hk1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hα : 1 ≤ α := by
    by_contra h
    have : (k : ℝ) ^ α < (k : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hk1 (lt_of_not_ge h)
    rw [Real.rpow_one] at this
    linarith
  rcases Nat.eq_zero_or_pos (f n k) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have : 0 ≤ (k : ℝ) * (α - 1) := mul_nonneg hk0.le (by linarith)
    have : 0 < (k : ℝ) / Real.log k := div_pos hk0 hlog
    linarith
  -- `k^f < (k+1)^f ≤ C(n+k,k) ≤ (n+k)^k / k!`
  have hc : ((k : ℝ) + 1) ^ f n k ≤ ((n + k).choose k : ℝ) := by
    exact_mod_cast succ_pow_f_le_choose n k
  have hlt : (k : ℝ) ^ f n k < ((k : ℝ) + 1) ^ f n k :=
    pow_lt_pow_left₀ (by linarith) hk0.le hpos.ne'
  have hch : ((n + k).choose k : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div k (n + k)
  have hnk : ((n + k : ℕ) : ℝ) ≤ (k : ℝ) ^ α := by push_cast; linarith
  have hfac : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k := Real.pow_div_factorial_le_exp _ hk0.le k
  have hfac0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk0 k
  have hkα : (0 : ℝ) < (k : ℝ) ^ α := Real.rpow_pos_of_pos hk0 α
  -- `k^f · k^k < (k^α)^k · e^k`
  have hmain : (k : ℝ) ^ f n k * (k : ℝ) ^ k < ((k : ℝ) ^ α) ^ k * Real.exp k := by
    calc (k : ℝ) ^ f n k * (k : ℝ) ^ k
        < ((n + k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) * (k : ℝ) ^ k :=
          mul_lt_mul_of_pos_right (hlt.trans_le (hc.trans hch)) hkk
      _ = ((n + k : ℕ) : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ ((k : ℝ) ^ α) ^ k * Real.exp k :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnk k) hfac
            (div_nonneg hkk.le hfac0.le) (pow_nonneg hkα.le k)
  have hlogs := Real.log_lt_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow hk0, Real.log_exp] at hlogs
  have key : (f n k : ℝ) * Real.log k < (k * (α - 1) + k / Real.log k) * Real.log k := by
    rw [add_mul, div_mul_cancel₀ _ hlog.ne']
    nlinarith
  exact lt_of_mul_lt_mul_right key hlog.le

end ErdosSwarm.Erdos1184
