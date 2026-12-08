import ErdosSwarm.Erdos5Normalization
import FormalConjectures.ErdosProblems.«453»

/-!
# Erdős Problem 453: Pomerance's negative answer

Erdős and Straus asked whether for all large `n` there is some `i < n` with
`p_n² < p_{n+i} p_{n-i}`. Pomerance (*The prime number graph*, Math. Comp. 1979) showed
that the answer is no: infinitely many `n` have `p_{n+i} p_{n-i} ≤ p_n²` for every `i < n`.

The proof is the supporting-line argument for the points `(k, log p_k)`.

* `exists_supporting_ge`: let `a : ℕ → ℝ` be unbounded above, with `a k - s k → -∞` for every
  `s > 0`. Then for every `N` there are `n ≥ N` and `s` with `a k ≤ a n + s (k - n)` for all `k`.
  Take `n` maximising `a k - s k` for a slope `s` small enough that the maximum is not attained
  below `N`.
* For `a k = log p_k` both hypotheses hold. `p_k ≥ k` gives the first. The accepted
  `ErdosSwarm.Erdos5.tendsto_log_nth_prime_div_log` gives `log p_k ≤ 2 log k` eventually, hence
  the second.
* At a point `n` with a supporting line, `a (n+i) + a (n-i) ≤ 2 a n`, i.e.
  `p_{n+i} p_{n-i} ≤ p_n²`.
-/

open Real Filter

namespace ErdosSwarm.Erdos453

/-- A sequence that is unbounded above and grows sublinearly has supporting lines at
arbitrarily large indices. -/
theorem exists_supporting_ge (a : ℕ → ℝ) (hub : ∀ B : ℝ, ∃ k, B < a k)
    (hsub : ∀ s : ℝ, 0 < s → ∀ c : ℝ, ∃ K, ∀ k ≥ K, a k - s * k < c) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ s : ℝ, ∀ k : ℕ, a k ≤ a n + s * ((k : ℝ) - n) := by
  -- a bound for the first `N` values
  set B : ℝ := ∑ k ∈ Finset.range N, |a k| with hB
  have hBk : ∀ k < N, a k ≤ B := by
    intro k hk
    calc a k ≤ |a k| := le_abs_self _
      _ ≤ B := Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 hk)
  obtain ⟨M, hM⟩ := hub (B + 1)
  set s : ℝ := 1 / ((M : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsM : s * M < 1 := by
    rw [hs, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  set g : ℕ → ℝ := fun k => a k - s * k with hg
  have hgM : B < g M := by simp only [hg]; linarith
  obtain ⟨K, hK⟩ := hsub s hs0 (g M)
  set T := Finset.range (max K (M + 1)) with hT
  have hMT : M ∈ T := Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right _ _))
  obtain ⟨n, hnT, hn⟩ := T.exists_max_image g ⟨M, hMT⟩
  have hall : ∀ k, g k ≤ g n := by
    intro k
    by_cases hk : k ∈ T
    · exact hn k hk
    · have hKk : K ≤ k := by
        rw [Finset.mem_range, not_lt] at hk
        exact le_trans (le_max_left _ _) hk
      exact (hK k hKk).le.trans (hn M hMT)
  refine ⟨n, ?_, s, fun k => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : g n ≤ B := by
      have : 0 ≤ s * (n : ℝ) := by positivity
      simp only [hg]
      linarith [hBk n hlt]
    linarith [hn M hMT]
  · have := hall k
    simp only [hg] at this
    linarith

/-- `log p_k` is unbounded above. -/
theorem log_nth_prime_unbounded (B : ℝ) : ∃ k, B < log (Nat.nth Nat.Prime k : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (exp B)
  refine ⟨k, ?_⟩
  have hk0 : (0 : ℝ) < k := lt_trans (exp_pos B) hk
  have hle : (k : ℝ) ≤ Nat.nth Nat.Prime k := by
    exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le k
  calc B = log (exp B) := (log_exp B).symm
    _ < log k := log_lt_log (exp_pos B) hk
    _ ≤ log (Nat.nth Nat.Prime k : ℝ) := log_le_log hk0 hle

/-- `log p_k - s k → -∞` for every slope `s > 0`. -/
theorem log_nth_prime_sub_lt (s : ℝ) (hs : 0 < s) (c : ℝ) :
    ∃ K, ∀ k ≥ K, log (Nat.nth Nat.Prime k : ℝ) - s * k < c := by
  have h2 : ∀ᶠ k : ℕ in atTop, log (Nat.nth Nat.Prime k : ℝ) ≤ 2 * log (k : ℝ) := by
    have hlt := (ErdosSwarm.Erdos5.tendsto_log_nth_prime_div_log).eventually
      (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    filter_upwards [hlt, eventually_gt_atTop 1] with k hk hk1
    have hl : 0 < log (k : ℝ) := log_pos (by exact_mod_cast hk1)
    rw [div_lt_iff₀ hl] at hk
    linarith
  have hlog : ∀ᶠ x : ℝ in atTop, log x ≤ (s / 4) * x := by
    have := isLittleO_log_id_atTop.bound (c := s / 4) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    simpa [abs_of_nonneg (log_nonneg hx1), abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] using hx
  have hlogN : ∀ᶠ k : ℕ in atTop, log (k : ℝ) ≤ (s / 4) * k :=
    tendsto_natCast_atTop_atTop.eventually hlog
  have hbig : ∀ᶠ k : ℕ in atTop, -c * (2 / s) < (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h2.and (hlogN.and hbig))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hk2, hkl, hkb⟩ := hK k hk
  have : -c < (s / 2) * k := by
    have := mul_lt_mul_of_pos_left hkb (show 0 < s / 2 by positivity)
    have e : s / 2 * (-c * (2 / s)) = -c := by field_simp
    linarith
  nlinarith

/-- **Pomerance.** For every `N` there is `n ≥ N` with `p_{n+i} p_{n-i} ≤ p_n²` for all
`i ≤ n`. -/
theorem exists_nth_prime_mul_le_sq (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ i ≤ n,
      Nat.nth Nat.Prime (n + i) * Nat.nth Nat.Prime (n - i) ≤ Nat.nth Nat.Prime n ^ 2 := by
  obtain ⟨n, hn, s, hsup⟩ := exists_supporting_ge (fun k => log (Nat.nth Nat.Prime k : ℝ))
    log_nth_prime_unbounded log_nth_prime_sub_lt N
  refine ⟨n, hn, fun i hi => ?_⟩
  have hpos : ∀ k, (0 : ℝ) < Nat.nth Nat.Prime k := fun k => by
    exact_mod_cast (Nat.prime_nth_prime k).pos
  have h1 := hsup (n + i)
  have h2 := hsup (n - i)
  rw [Nat.cast_sub hi] at h2
  push_cast at h1
  have hsum : log ((Nat.nth Nat.Prime (n + i) : ℝ) * Nat.nth Nat.Prime (n - i)) ≤
      log ((Nat.nth Nat.Prime n : ℝ) ^ 2) := by
    rw [log_mul (hpos _).ne' (hpos _).ne', log_pow]
    push_cast
    linarith
  have := (log_le_log_iff (mul_pos (hpos _) (hpos _)) (pow_pos (hpos _) 2)).1 hsum
  exact_mod_cast this

/-- FC `erdos_453`: the answer to Erdős Problem 453 is no. -/
theorem not_eventuallyHasPrimeWitness : ¬ Erdos453.EventuallyHasPrimeWitness := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hn, hle⟩ := exists_nth_prime_mul_le_sq N
  obtain ⟨i, hi, hlt⟩ := hN n hn
  exact absurd (hle i hi.le) (not_le.2 hlt)

theorem erdos_453 : type_of% @_root_.Erdos453.erdos_453 := not_eventuallyHasPrimeWitness

end ErdosSwarm.Erdos453
