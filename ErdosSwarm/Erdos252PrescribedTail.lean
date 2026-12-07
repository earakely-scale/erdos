import ErdosSwarm.Erdos252StirlingPrefix
import ErdosSwarm.Erdos252CoprimeCofactor

/-!
# Erdős #252: the factorial tail when the last cofactor has a prescribed factor

Fix `k ≥ 2` and `d`. Suppose `(k!)^k ∣ n`, the cofactors `n/j + 1` are prime for `1 ≤ j < k`,
and the last cofactor is `q = n/k + 1 = d * u` with `u` coprime to `d * M!`. Then
`σₖ(n+k) = σₖ(k) σₖ(d) σₖ(u)`, and `uᵏ ≤ σₖ(u) ≤ (1 + 1/M) uᵏ` by the complementary-divisor
bound. Since `k q = n + k` and `(n+1)ᵏ ≤ (n+k)↓k ≤ (n+k)ᵏ`, the last scaled term exceeds its
prime-cofactor model by about `lastCofactorShift k d = (σₖ(k)/kᵏ)(σₖ(d)/dᵏ - 1)`.

Hence, for `M` and `n` large, the whole scaled tail `∑' i, sigmaTailTerm k (n+1) i` lies
within `ε` of an integer plus `sigmaStirlingConstant k + lastCofactorShift k d`
(`sigma_tail_near_stirling_add_shift`). This is deterministic: no prime-tuple hypothesis is
assumed.
-/

namespace ErdosSwarm.Erdos252

open Finset Filter Topology
open scoped Nat ArithmeticFunction.sigma

/-- The shift `(σₖ(k)/kᵏ)(σₖ(d)/dᵏ - 1)` of the limiting tail when the last cofactor has the
factor `d`. It vanishes at `d = 1`. -/
noncomputable def lastCofactorShift (k d : ℕ) : ℝ :=
  ((σ k k : ℝ) / (k : ℝ) ^ k) * ((σ k d : ℝ) / (d : ℝ) ^ k - 1)

theorem lastCofactorShift_one (k : ℕ) : lastCofactorShift k 1 = 0 := by
  simp [lastCofactorShift]

/-- For a prime `d`, the shift is `σₖ(k)/(kᵏ dᵏ)`. -/
theorem lastCofactorShift_prime {k d : ℕ} (hd : d.Prime) :
    lastCofactorShift k d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k) := by
  have hσ : σ k d = 1 + d ^ k := by
    rw [ArithmeticFunction.sigma_apply, hd.divisors, sum_pair hd.one_lt.ne, one_pow]
  have hd0 : (d : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne_zero)
  rw [lastCofactorShift, hσ]
  push_cast
  field_simp
  ring

/-- Two-sided bounds for the exact last-cofactor excess. Write `q = n/k + 1 = d * u` with `u`
coprime to `d * M!`. The lower bound loses `σₖ(k)/(n+1)`; the upper bound adds the factor
`((n+k)/(n+1))ᵏ` and the relative excess `1/M` of `σₖ(u)`. -/
theorem last_cofactor_excess_bounds {k d M n u : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) (hkn : k ∣ n)
    (hq : n / k + 1 = d * u) (hu : u.Coprime (d * M !)) :
    lastCofactorShift k d - (σ k k : ℝ) / ((n : ℝ) + 1) ≤
        (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
          ((n + k).descFactorial k : ℝ) ∧
      (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
          ((n + k).descFactorial k : ℝ) ≤
        (lastCofactorShift k d + (σ k k : ℝ) / (k : ℝ) ^ k * ((σ k d : ℝ) / (d : ℝ) ^ k) / M) *
          (((n : ℝ) + k) / ((n : ℝ) + 1)) ^ k := by
  have hk₀ : 0 < k := by omega
  have hd₀ : d ≠ 0 := by rintro rfl; simp at hq
  have hu₀ : u ≠ 0 := by rintro rfl; simp at hq
  have hud : u.Coprime d := Nat.Coprime.coprime_dvd_right (dvd_mul_right d _) hu
  have huM : u.Coprime M ! := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ d) hu
  have hσq : σ k (n / k + 1) = σ k d * σ k u := by
    rw [hq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hud.symm]
  obtain ⟨hσu₁, hσu₂⟩ := sigma_le_of_coprime_factorial hk hM huM
  have hσd : (d : ℝ) ^ k ≤ (σ k d : ℝ) := by exact_mod_cast pow_le_sigma (by omega) d
  -- The falling factorial lies between `(n+1)^k` and `(n+k)^k = (k d u)^k`.
  have hkq : (k : ℝ) * ((d : ℝ) * u) = (n : ℝ) + k := by
    have : k * (d * u) = n + k := by rw [← hq, mul_add, Nat.mul_div_cancel' hkn, mul_one]
    exact_mod_cast this
  have hD₁ : ((n : ℝ) + 1) ^ k ≤ ((n + k).descFactorial k : ℝ) := by
    have := Nat.pow_sub_le_descFactorial (n + k) k
    rw [show n + k + 1 - k = n + 1 by omega] at this
    exact_mod_cast this
  have hD₂ : ((n + k).descFactorial k : ℝ) ≤ ((n : ℝ) + k) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow (n + k) k
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1k : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ k := le_self_pow₀ (by linarith) (by omega)
  set D : ℝ := ((n + k).descFactorial k : ℝ) with hD
  have hD₀ : 0 < D := lt_of_lt_of_le (pow_pos hn1 k) hD₁
  set s : ℝ := (σ k k : ℝ) with hs
  have hs₀ : 0 ≤ s := Nat.cast_nonneg _
  set a : ℝ := (σ k d : ℝ) with ha
  set U : ℝ := (σ k u : ℝ) with hU
  have hdr : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd₀
  have hur : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hu₀
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hqcast : ((n / k + 1 : ℕ) : ℝ) = (d : ℝ) * u := by rw [hq]; push_cast; ring
  rw [hσq, hqcast]
  push_cast
  rw [← hU, ← ha]
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · -- Lower bound: `σₖ(q) - qᵏ ≥ (σₖ(d) - dᵏ) uᵏ` and `D ≤ (k d u)ᵏ`.
    have hnum : (a - (d : ℝ) ^ k) * (u : ℝ) ^ k ≤ a * U - ((d : ℝ) * u) ^ k := by
      rw [mul_pow]; nlinarith
    have hnn : 0 ≤ (a - (d : ℝ) ^ k) * (u : ℝ) ^ k := mul_nonneg (by linarith) (by positivity)
    have hDle : D ≤ ((k : ℝ) * ((d : ℝ) * u)) ^ k := by rw [hkq]; exact hD₂
    have h1 : s * ((a - (d : ℝ) ^ k) * (u : ℝ) ^ k) / ((k : ℝ) * ((d : ℝ) * u)) ^ k ≤
        s * (a * U - ((d : ℝ) * u) ^ k) / D := by
      calc s * ((a - (d : ℝ) ^ k) * (u : ℝ) ^ k) / ((k : ℝ) * ((d : ℝ) * u)) ^ k
          ≤ s * ((a - (d : ℝ) ^ k) * (u : ℝ) ^ k) / D :=
            div_le_div_of_nonneg_left (mul_nonneg hs₀ hnn) hD₀ hDle
        _ ≤ s * (a * U - ((d : ℝ) * u) ^ k) / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hs₀) hD₀.le
    have h2 : s * ((a - (d : ℝ) ^ k) * (u : ℝ) ^ k) / ((k : ℝ) * ((d : ℝ) * u)) ^ k =
        lastCofactorShift k d := by
      rw [lastCofactorShift, ← hs, ← ha]
      field_simp
      ring
    have h3 : s / D ≤ s / ((n : ℝ) + 1) := div_le_div_of_nonneg_left hs₀ hn1 (hn1k.trans hD₁)
    have h4 : s * (a * U - (1 + ((d : ℝ) * u) ^ k)) / D =
        s * (a * U - ((d : ℝ) * u) ^ k) / D - s / D := by ring
    rw [h4]
    linarith
  · -- Upper bound: `σₖ(q) - 1 - qᵏ ≤ (σₖ(d)(1 + 1/M) - dᵏ) uᵏ` and `D ≥ (n+1)ᵏ`.
    have hnum : a * U - (1 + ((d : ℝ) * u) ^ k) ≤
        (a * (1 + 1 / (M : ℝ)) - (d : ℝ) ^ k) * (u : ℝ) ^ k := by
      have : a * U ≤ a * ((1 + 1 / (M : ℝ)) * (u : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hσu₂ (Nat.cast_nonneg _)
      rw [mul_pow]; nlinarith
    have hc : 0 ≤ (a * (1 + 1 / (M : ℝ)) - (d : ℝ) ^ k) * (u : ℝ) ^ k := by
      apply mul_nonneg _ (by positivity)
      have : 0 ≤ a * (1 / (M : ℝ)) := by positivity
      nlinarith
    calc s * (a * U - (1 + ((d : ℝ) * u) ^ k)) / D
        ≤ s * ((a * (1 + 1 / (M : ℝ)) - (d : ℝ) ^ k) * (u : ℝ) ^ k) / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hs₀) hD₀.le
      _ ≤ s * ((a * (1 + 1 / (M : ℝ)) - (d : ℝ) ^ k) * (u : ℝ) ^ k) / ((n : ℝ) + 1) ^ k :=
          div_le_div_of_nonneg_left (mul_nonneg hs₀ hc) (pow_pos hn1 k) hD₁
      _ = _ := by
        rw [lastCofactorShift, ← hs, ← ha, ← hkq, div_pow]
        field_simp
        ring

/-- `((n+k)/(n+1))ᵏ → 1`. -/
theorem tendsto_add_div_add_one_pow (k : ℕ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + k) / ((n : ℝ) + 1)) ^ k) atTop (𝓝 1) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((k : ℝ) - 1)).const_add 1
  have h' := h.pow k
  simp only [mul_zero, add_zero, one_pow] at h'
  refine h'.congr fun n => ?_
  congr 1
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The limiting factorial tail with a prescribed factor in the last cofactor.**
For `k ≥ 2`, any `d` and `ε > 0` there are `M, N > 0` such that whenever `n ≥ N`,
`(k!)^k ∣ n`, the cofactors `n/j + 1` are prime for `1 ≤ j < k`, and `n/k + 1 = d * u` with
`u` coprime to `d * M!`, the whole scaled tail is within `ε` of an integer plus
`sigmaStirlingConstant k + lastCofactorShift k d`. -/
theorem sigma_tail_near_stirling_add_shift {k : ℕ} (hk : 2 ≤ k) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ ∀ n u : ℕ, N ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → n / k + 1 = d * u → u.Coprime (d * M !) →
      ∃ z : ℤ, |(∑' i, sigmaTailTerm k (n + 1) i) - z - (sigmaStirlingConstant k : ℝ) -
        lastCofactorShift k d| < ε := by
  obtain ⟨B, hB, hpre⟩ := sigma_tail_prefix_stirling_approx_last_exact hk
  set s : ℝ := (σ k k : ℝ)
  set K : ℝ := s / (k : ℝ) ^ k * ((σ k d : ℝ) / (d : ℝ) ^ k)
  have hK : 0 ≤ K := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 * K / ε)
  set M := M₀ + 1
  have hMpos : (0 : ℝ) < M := by positivity
  have hKM : K / M < ε / 4 := by
    rw [div_lt_iff₀ hMpos]
    have : 4 * K / ε < M := by push_cast [M]; linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  set c : ℝ := lastCofactorShift k d + K / M
  -- Eventual smallness of the `n`-dependent errors.
  have e1 : ∀ᶠ n : ℕ in atTop, 7 / 4 * (2 : ℝ) ^ k / (n : ℝ) < ε / 4 :=
    (tendsto_const_div_atTop_nhds_zero_nat (7 / 4 * (2 : ℝ) ^ k)).eventually
      (gt_mem_nhds (by linarith))
  have e2 : ∀ᶠ n : ℕ in atTop, B / ((n : ℝ) + 1) < ε / 4 := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))] with n hn
    simpa only [mul_one_div] using hn
  have e3 : ∀ᶠ n : ℕ in atTop, s / ((n : ℝ) + 1) < ε := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
    simpa only [mul_one_div] using hn
  have e4 : ∀ᶠ n : ℕ in atTop, c * (((n : ℝ) + k) / ((n : ℝ) + 1)) ^ k < c + ε / 4 := by
    have h := (tendsto_add_div_add_one_pow k).const_mul c
    rw [mul_one] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((((e1.and e2).and e3).and e4).and (eventually_ge_atTop (k ^ 2 + 1)))
  refine ⟨M, N₀, by omega, ?_, ?_⟩
  · have := (hN₀ N₀ le_rfl).2
    have : 0 < k ^ 2 + 1 := by omega
    omega
  intro n u hn hdiv hp hq hu
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hN₀ n hn
  have hsq : k ^ 2 ≤ n := by omega
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hkn : k ∣ n :=
    (Nat.dvd_factorial (by omega) le_rfl).trans ((dvd_pow_self _ (by omega)).trans hdiv)
  obtain ⟨z, hz₀, hz⟩ := hpre n hsq hdiv hp
  obtain ⟨hE₁, hE₂⟩ := last_cofactor_excess_bounds hk (by omega : 1 ≤ M) hkn hq hu
  obtain ⟨hT₀, hT⟩ := sigma_tail_sub_prefix_bounds hk (by omega : k ≤ n + 1)
  have hn' : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [hn'] at hT
  refine ⟨z, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith
  · have : c = lastCofactorShift k d + K / M := rfl
    linarith

end ErdosSwarm.Erdos252
