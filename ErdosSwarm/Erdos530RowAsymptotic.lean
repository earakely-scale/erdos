import ErdosSwarm.Erdos530RowChebyshev

/-!
# Rows in Erdős problem 530: the asymptotic row estimate from a window of primes

Asymptotic evaluation of inequality (3) of Theorem 2 in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2, at a prime of a window
`(λ √(kL), μ λ √(kL)]`, given a lower bound `e * y ≤ θ (μ y) - θ y` for the primes of `(y, μ y]`
(`eventually_sidon_rows_of_window`). With `q = t √(kL)` the estimate is
`s(A)/√N ≥ √σ f(t) - o(1)`, `f t = (1 - 1/(2t²))/t` (`rowCoeff`), and `f` on an interval is at
least its smaller endpoint value (`min_rowCoeff_le`).

* `eventually_sidon_rows_chebyshev` (display (4′) of the note): no unproved input. Chebyshev's
  bounds give the window weight for every `μ > 2` (`eventually_theta_window`); with
  `λ = √14/4` (`λ² = 7/8`) and `μ ↓ 2` the coefficient is `6 √14 / 49 = 0.458…`, for sequences with
  `k ≥ 2`, `kL → ∞`, `k/L → 0`, `k log D / √(kL) → 0` and `N ≥ σ k L`.
* `eventually_sidon_rows_of_short_windows` (the asymptotic (4) of the note, conditional): if
  for every `μ > 1` the primes of `(y, μ y]` have weight at least `e y` for large `y`, the
  coefficient is `2 √6 / 9 = c₀ √2`. That hypothesis follows from the prime number theorem, which
  is NOT proved in this repository; it is an explicit hypothesis of the theorem.

Sequences are indexed by `n : ℕ`; the sets `B n` live in one additive commutative monoid and have
integer row labels. Not in this file: the integer model for real labels
(`Erdos530IntegerKernel`) and the same estimates for real row labels (`Erdos530RealRows`).
-/

namespace ErdosSwarm.Erdos530RowAsymptotic

open Finset Chebyshev Filter Topology

/-- Inequality (3) cleared of its lower-order terms: from
`2q(q-1)(N - ℓL) ≤ 2q²(q-1)s + N(k-1)(L+q-2)`, `ℓL ≤ ε₁N` and `k ≤ ε₂q` one gets
`2q²N(1 - ε₁ - ε₂/2) ≤ 2q³s + NkL`. -/
theorem row_ineq_cleared {N k L q s ℓ ε₁ ε₂ : ℝ}
    (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hin : 2 * q * (q - 1) * (N - ℓ * L) ≤ 2 * q ^ 2 * (q - 1) * s + N * (k - 1) * (L + q - 2))
    (h1 : ℓ * L ≤ ε₁ * N) (h2 : k ≤ ε₂ * q) :
    2 * q ^ 2 * N * (1 - (ε₁ + ε₂ / 2)) ≤ 2 * q ^ 3 * s + N * (k * L) := by
  have hq0 : 0 < q := by linarith
  have hq1' : 0 < q - 1 := by linarith
  have hX : (k - 1) * (L + q - 2) * q ≤ k * (q - 1) * (L + q) := by
    have a1 : (k - 1) * q ≤ k * (q - 1) := by
      have : (k - 1) * q = k * (q - 1) - (q - k) := by ring
      linarith
    have a2 : L + q - 2 ≤ L + q := by linarith
    have a3 : 0 ≤ L + q - 2 := by linarith
    have a4 : 0 ≤ k * (q - 1) := mul_nonneg (by linarith) hq1'.le
    calc (k - 1) * (L + q - 2) * q = ((k - 1) * q) * (L + q - 2) := by ring
      _ ≤ (k * (q - 1)) * (L + q - 2) := mul_le_mul_of_nonneg_right a1 a3
      _ ≤ (k * (q - 1)) * (L + q) := mul_le_mul_of_nonneg_left a2 a4
      _ = k * (q - 1) * (L + q) := by ring
  have hA0 : 2 * q ^ 2 * (N - ℓ * L) ≤ 2 * q ^ 3 * s + N * k * (L + q) := by
    have h3 : (q - 1) * (2 * q ^ 2 * (N - ℓ * L)) ≤
        (q - 1) * (2 * q ^ 3 * s + N * k * (L + q)) := by
      have h4 := mul_le_mul_of_nonneg_left hin hq0.le
      have hNX := mul_le_mul_of_nonneg_left hX hN
      have e1 : (q - 1) * (2 * q ^ 2 * (N - ℓ * L)) = q * (2 * q * (q - 1) * (N - ℓ * L)) := by
        ring
      have e2 : (q - 1) * (2 * q ^ 3 * s + N * k * (L + q)) =
          q * (2 * q ^ 2 * (q - 1) * s) + N * (k * (q - 1) * (L + q)) := by ring
      have e3 : q * (2 * q ^ 2 * (q - 1) * s + N * (k - 1) * (L + q - 2)) =
          q * (2 * q ^ 2 * (q - 1) * s) + N * ((k - 1) * (L + q - 2) * q) := by ring
      rw [e1, e2]
      rw [e3] at h4
      linarith
    exact le_of_mul_le_mul_left h3 hq1'
  have b1 : 2 * q ^ 2 * (ℓ * L) ≤ 2 * q ^ 2 * (ε₁ * N) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have b2 : N * q * k ≤ N * q * (ε₂ * q) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e4 : 2 * q ^ 2 * N * (1 - (ε₁ + ε₂ / 2)) =
      2 * q ^ 2 * (N - ℓ * L) + 2 * q ^ 2 * (ℓ * L) - 2 * q ^ 2 * (ε₁ * N) - N * q * (ε₂ * q) := by
    ring
  have e5 : 2 * q ^ 3 * s + N * k * (L + q) = 2 * q ^ 3 * s + N * (k * L) + N * q * k := by ring
  rw [e4]
  rw [e5] at hA0
  linarith

/-- The coefficient hypothesis in polynomial form. -/
theorem coeff_poly {c' t : ℝ} (ht0 : 0 < t) (hct : c' ≤ (1 - 1 / (2 * t ^ 2)) / t) :
    2 * t ^ 3 * c' ≤ 2 * t ^ 2 - 1 := by
  rw [le_div_iff₀ ht0] at hct
  have h6 : 1 / (2 * t ^ 2) * (2 * t ^ 2) = 1 := by field_simp
  have h7 := mul_le_mul_of_nonneg_right hct (by positivity : (0 : ℝ) ≤ 2 * t ^ 2)
  calc 2 * t ^ 3 * c' = c' * t * (2 * t ^ 2) := by ring
    _ ≤ (1 - 1 / (2 * t ^ 2)) * (2 * t ^ 2) := h7
    _ = 2 * t ^ 2 - 1 := by rw [sub_mul, one_mul, h6]

/-- The real computation behind the asymptotic row estimate: inequality (3) at `q = t R`,
`R = √(kL)`, `lam ≤ t ≤ μ lam`, gives `|S| ≥ √σ √N (c' - (ε₁ + ε₂/2)/lam)` when
`c' ≤ (1 - 1/(2t²))/t` on `[lam, μ lam]`. -/
theorem sqrt_mul_le_card_of_row_ineq {N k L q s ℓ lam μ σ c' ε₁ ε₂ R : ℝ}
    (hR : 0 < R) (hR2 : R ^ 2 = k * L) (hlam : 0 < lam)
    (hq1 : lam * R < q) (hq2 : q ≤ μ * (lam * R)) (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hs : 0 ≤ s) (hσ : 0 < σ)
    (hin : 2 * q * (q - 1) * (N - ℓ * L) ≤ 2 * q ^ 2 * (q - 1) * s + N * (k - 1) * (L + q - 2))
    (h1 : ℓ * L ≤ ε₁ * N) (h2 : k ≤ ε₂ * q) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hdens : σ * (k * L) ≤ N)
    (hc' : ∀ t : ℝ, lam ≤ t → t ≤ μ * lam → c' ≤ (1 - 1 / (2 * t ^ 2)) / t) :
    √σ * √N * (c' - (ε₁ + ε₂ / 2) / lam) ≤ s := by
  have hA := row_ineq_cleared hq hk1 hkq hL hN hin h1 h2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ε₁ + ε₂ / 2 := ⟨_, rfl⟩
  rw [← hε] at hA ⊢
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  by_cases ht : c' - ε / lam < 0
  · have : √σ * √N * (c' - ε / lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le
    linarith
  rw [not_lt] at ht
  obtain ⟨t, ht_def⟩ : ∃ t, t = q / R := ⟨_, rfl⟩
  have hqt : q = t * R := by
    rw [ht_def]
    field_simp
  have ht1 : lam ≤ t := by
    rw [ht_def, le_div_iff₀ hR]
    linarith
  have ht2 : t ≤ μ * lam := by
    rw [ht_def, div_le_iff₀ hR]
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le hlam ht1
  have hct' := coeff_poly ht0 (hc' t ht1 ht2)
  have hsR : N * (c' - ε / lam) ≤ s * R := by
    have hA' : 2 * t ^ 2 * N * (1 - ε) ≤ 2 * t ^ 3 * (s * R) + N := by
      rw [hqt, ← hR2] at hA
      have hR2pos : 0 < R ^ 2 := by positivity
      have h5 : R ^ 2 * (2 * t ^ 2 * N * (1 - ε)) ≤ R ^ 2 * (2 * t ^ 3 * (s * R) + N) := by
        have e1 : R ^ 2 * (2 * t ^ 2 * N * (1 - ε)) = 2 * (t * R) ^ 2 * N * (1 - ε) := by ring
        have e2 : R ^ 2 * (2 * t ^ 3 * (s * R) + N) = 2 * (t * R) ^ 3 * s + N * R ^ 2 := by ring
        rw [e1, e2]
        exact hA
      exact le_of_mul_le_mul_left h5 hR2pos
    have hεt : ε / t ≤ ε / lam := div_le_div_of_nonneg_left hε0 hlam ht1
    have h8 : 2 * t ^ 3 * (N * (c' - ε / t)) ≤ 2 * t ^ 3 * (s * R) := by
      have e1 : 2 * t ^ 3 * (N * (c' - ε / t)) = N * (2 * t ^ 3 * c') - 2 * t ^ 2 * N * ε := by
        field_simp
      have h9 := mul_le_mul_of_nonneg_left hct' hN
      have e2 : N * (2 * t ^ 2 - 1) = 2 * t ^ 2 * N - N := by ring
      have e3 : 2 * t ^ 2 * N * (1 - ε) = 2 * t ^ 2 * N - 2 * t ^ 2 * N * ε := by ring
      rw [e1]
      rw [e2] at h9
      rw [e3] at hA'
      linarith
    have h10 : N * (c' - ε / t) ≤ s * R := le_of_mul_le_mul_left h8 (by positivity)
    have h11 : N * (c' - ε / lam) ≤ N * (c' - ε / t) :=
      mul_le_mul_of_nonneg_left (by linarith) hN
    linarith
  have hsqrt : √σ * R ≤ √N := by
    have h12 : √(σ * R ^ 2) ≤ √N := Real.sqrt_le_sqrt (by rw [hR2]; exact hdens)
    rwa [Real.sqrt_mul hσ.le, Real.sqrt_sq hR.le] at h12
  have hNN : √N * √N = N := Real.mul_self_sqrt hN
  have h13 : (√σ * √N * (c' - ε / lam)) * R ≤ s * R := by
    have h14 : √σ * R * √N ≤ √N * √N := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    have h15 := mul_le_mul_of_nonneg_right h14 ht
    rw [hNN] at h15
    have e4 : √σ * √N * (c' - ε / lam) * R = √σ * R * √N * (c' - ε / lam) := by ring
    rw [e4]
    linarith
  exact le_of_mul_le_mul_right h13 hR

/-- **The asymptotic row estimate from a window of primes.** Let `B n` have row coordinates
`(x n, j n)` with `k n` integer labels of differences at most `D n` and offsets below `L n`, with
`k L → ∞`, `k / L → 0`, `k log D / √(k L) → 0`, eventually `k ≥ k₀` where `lam² k₀ > 1`, and
eventually `|B| ≥ σ k L`. Suppose the primes of `(y, μ y]` have weight `θ (μ y) - θ y ≥ e y` for
large `y`, and `c' ≤ (1 - 1/(2t²))/t` on `[lam, μ lam]`. Then for every `c < √σ c'`, eventually
`B n` has a Sidon subset of size at least `c √|B n|`. -/
theorem eventually_sidon_rows_of_window {α : Type*} [AddCommMonoid α]
    (B : ℕ → Finset α) (x : ℕ → α → ℤ) (j : ℕ → α → ℕ) (k L D : ℕ → ℕ)
    (hkdef : ∀ n, k n = ((B n).image (x n)).card)
    (hD : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n b - x n a ≤ (D n : ℤ))
    (hj : ∀ n, ∀ a ∈ B n, j n a < L n)
    (hinj : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n a = x n b → j n a = j n b → a = b)
    (hsum : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
      x n a + x n b = x n c + x n d ∧ j n a + j n b = j n c + j n d)
    (lam μ e σ c' : ℝ) (hlam : 0 < lam) (he : 0 < e) (hσ : 0 < σ)
    (hwin : ∀ᶠ y : ℝ in atTop, e * y ≤ θ (μ * y) - θ y)
    (hc' : ∀ t : ℝ, lam ≤ t → t ≤ μ * lam → c' ≤ (1 - 1 / (2 * t ^ 2)) / t)
    (k₀ : ℕ) (hk₀ : 1 < lam ^ 2 * k₀)
    (hk : ∀ᶠ n in atTop, k₀ ≤ k n)
    (hdens : ∀ᶠ n in atTop, σ * ((k n : ℝ) * L n) ≤ (B n).card)
    (hkL : Tendsto (fun n => (k n : ℝ) * L n) atTop atTop)
    (hratio : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 0))
    (hlog : Tendsto (fun n => (k n : ℝ) * Real.log (D n) / √((k n : ℝ) * L n)) atTop (𝓝 0))
    (c : ℝ) (hc : c < √σ * c') :
    ∀ᶠ n in atTop, ∃ S ⊆ B n, IsSidon (S : Set α) ∧ c * √((B n).card : ℝ) ≤ S.card := by
  have hk₀pos : 0 < k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h | h
    · rw [h] at hk₀
      norm_num at hk₀
    · exact h
  have hk₀R : (0 : ℝ) < k₀ := by exact_mod_cast hk₀pos
  have hgap : 0 < lam ^ 2 - 1 / k₀ := by
    have : 1 / (k₀ : ℝ) < lam ^ 2 := by
      rw [div_lt_iff₀ hk₀R]
      linarith
    linarith
  have hden : 0 < 2 * e * lam * σ := mul_pos (mul_pos (mul_pos two_pos he) hlam) hσ
  have hRtop : Tendsto (fun n => √((k n : ℝ) * L n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hkL
  have hQtop : Tendsto (fun n => lam * √((k n : ℝ) * L n)) atTop atTop :=
    hRtop.const_mul_atTop hlam
  have ev1 : ∀ᶠ n in atTop, e * (lam * √((k n : ℝ) * L n)) ≤
      θ (μ * (lam * √((k n : ℝ) * L n))) - θ (lam * √((k n : ℝ) * L n)) :=
    hQtop.eventually hwin
  have ev2 : ∀ᶠ n in atTop, 1 ≤ lam * √((k n : ℝ) * L n) := hQtop.eventually_ge_atTop 1
  have ev3 : ∀ᶠ n in atTop, lam / (lam ^ 2 - 1 / k₀) ≤ √((k n : ℝ) * L n) :=
    hRtop.eventually_ge_atTop _
  have hsq : Tendsto (fun n => √((k n : ℝ) / L n)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hratio
  have ev4 : ∀ᶠ n in atTop, √((k n : ℝ) / L n) < lam := by
    have hsq' := hsq
    rw [Real.sqrt_zero] at hsq'
    exact hsq'.eventually (gt_mem_nhds hlam)
  have hεt : Tendsto (fun n => √σ * (c' - ((k n : ℝ) * Real.log (D n) / √((k n : ℝ) * L n) /
      (2 * e * lam * σ) + √((k n : ℝ) / L n) / lam / 2) / lam)) atTop
      (𝓝 (√σ * (c' - (0 / (2 * e * lam * σ) + √0 / lam / 2) / lam))) :=
    (tendsto_const_nhds.sub
      (((hlog.div_const _).add ((hsq.div_const _).div_const _)).div_const _)).const_mul _
  have ev5 : ∀ᶠ n in atTop, c < √σ * (c' - ((k n : ℝ) * Real.log (D n) / √((k n : ℝ) * L n) /
      (2 * e * lam * σ) + √((k n : ℝ) / L n) / lam / 2) / lam) :=
    hεt.eventually (lt_mem_nhds (by simpa using hc))
  filter_upwards [hk, hdens, ev1, ev2, ev3, ev4, ev5] with n hkn hdn h1 h2 h3 h4 h5
  obtain ⟨R, hRdef⟩ : ∃ R, R = √((k n : ℝ) * L n) := ⟨_, rfl⟩
  rw [← hRdef] at h1 h2 h3 h5
  have hR : 0 < R := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hlam.le hcon
    linarith
  have hR2 : R ^ 2 = (k n : ℝ) * L n := by
    rw [hRdef]
    exact Real.sq_sqrt (by positivity)
  have hkn1 : 1 ≤ k n := le_trans hk₀pos hkn
  have hk1 : (1 : ℝ) ≤ k n := by exact_mod_cast hkn1
  have hk₀k : (k₀ : ℝ) ≤ k n := by exact_mod_cast hkn
  have hLpos : (0 : ℝ) < L n := by
    by_contra hcon
    rw [not_lt] at hcon
    have hL0 : (L n : ℝ) = 0 := le_antisymm hcon (Nat.cast_nonneg _)
    rw [hL0, mul_zero] at hR2
    have : 0 < R ^ 2 := by positivity
    linarith
  have hLle : (L n : ℝ) ≤ lam * R * (lam * R - 1) := by
    have a1 : (k₀ : ℝ) * L n ≤ R ^ 2 := by
      rw [hR2]
      exact mul_le_mul_of_nonneg_right hk₀k hLpos.le
    have a2 : lam ≤ (lam ^ 2 - 1 / k₀) * R := by rwa [div_le_iff₀' hgap] at h3
    have a3 : lam * R ≤ (lam ^ 2 - 1 / k₀) * R * R := mul_le_mul_of_nonneg_right a2 hR.le
    have a4 : (L n : ℝ) ≤ R ^ 2 / k₀ := by
      rw [le_div_iff₀ hk₀R]
      linarith
    have e1 : (lam ^ 2 - 1 / k₀) * R * R = lam ^ 2 * R ^ 2 - R ^ 2 / k₀ := by ring
    have e2 : lam * R * (lam * R - 1) = lam ^ 2 * R ^ 2 - lam * R := by ring
    rw [e2]
    rw [e1] at a3
    linarith
  have hθ : θ (lam * R) < θ (μ * (lam * R)) := by
    have : 0 < e * (lam * R) := mul_pos he (mul_pos hlam hR)
    linarith
  obtain ⟨q, hqp, hq1, hq2, ℓ, hℓ, S, hSB, hS, hineq⟩ :=
    Erdos530RowChebyshev.exists_prime_sidon_subset_of_int_rows_theta (B n) (x n) (j n) (L n)
      (lam * R) (μ * (lam * R)) h2 hLle hθ (D n) (hD n) (hj n) (hinj n) (hsum n)
  refine ⟨S, hSB, hS, ?_⟩
  rw [← hkdef n] at hℓ hineq
  have hq2' : 2 ≤ q := hqp.two_le
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2'
  have hin : 2 * (q : ℝ) * (q - 1) * ((B n).card - ℓ * L n) ≤
      2 * (q : ℝ) ^ 2 * (q - 1) * S.card + (B n).card * ((k n : ℝ) - 1) * (L n + q - 2) := by
    have hc1 : ((B n).card : ℝ) - ℓ * L n ≤ (((B n).card - ℓ * L n : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (le_tsub_add : (B n).card ≤ (B n).card - ℓ * L n + ℓ * L n)
    have hcast : ((2 * q * (q - 1) * ((B n).card - ℓ * L n) : ℕ) : ℝ) ≤
        ((2 * q ^ 2 * (q - 1) * S.card + (B n).card * (k n - 1) * (L n + q - 2) : ℕ) : ℝ) := by
      exact_mod_cast hineq
    push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub hkn1,
      Nat.cast_sub (show 2 ≤ L n + q by omega)] at hcast
    have hnn : (0 : ℝ) ≤ 2 * (q : ℝ) * (q - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hc1 hnn
    linarith
  have hlogD : 0 ≤ Real.log (D n) := Real.log_natCast_nonneg _
  have hchoose : ((k n).choose 2 : ℝ) ≤ (k n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    have e1 : (k n : ℝ) * (k n - 1) = (k n : ℝ) ^ 2 - k n := by ring
    rw [e1]
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (k n : ℝ) * Real.log (D n) / R := ⟨_, rfl⟩
  rw [← hδ] at h5
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact div_nonneg (mul_nonneg (by linarith) hlogD) hR.le
  have hδR : δ * R = (k n : ℝ) * Real.log (D n) := by
    rw [hδ]
    field_simp
  have hℓ1 : (ℓ : ℝ) * (2 * e * lam) ≤ δ * k n := by
    have b1 : (ℓ : ℝ) * (e * (lam * R)) ≤ ℓ * (θ (μ * (lam * R)) - θ (lam * R)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have b2 : ((k n).choose 2 : ℝ) * Real.log (D n) ≤ (k n : ℝ) ^ 2 / 2 * Real.log (D n) :=
      mul_le_mul_of_nonneg_right hchoose hlogD
    have b3 : (ℓ : ℝ) * (2 * e * lam) * R ≤ δ * k n * R := by
      have e1 : (ℓ : ℝ) * (2 * e * lam) * R = 2 * (ℓ * (e * (lam * R))) := by ring
      have e2 : δ * k n * R = 2 * ((k n : ℝ) ^ 2 / 2 * Real.log (D n)) := by
        calc δ * k n * R = (δ * R) * k n := by ring
          _ = (k n : ℝ) * Real.log (D n) * k n := by rw [hδR]
          _ = 2 * ((k n : ℝ) ^ 2 / 2 * Real.log (D n)) := by ring
      rw [e1, e2]
      linarith
    exact le_of_mul_le_mul_right b3 hR
  have h1core : (ℓ : ℝ) * L n ≤ δ / (2 * e * lam * σ) * (B n).card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have c1 : (ℓ : ℝ) * (2 * e * lam) * (σ * L n) ≤ δ * k n * (σ * L n) :=
      mul_le_mul_of_nonneg_right hℓ1 (mul_nonneg hσ.le hLpos.le)
    have c2 : δ * (σ * ((k n : ℝ) * L n)) ≤ δ * (B n).card :=
      mul_le_mul_of_nonneg_left hdn hδ0
    have e1 : (ℓ : ℝ) * L n * (2 * e * lam * σ) = ℓ * (2 * e * lam) * (σ * L n) := by ring
    have e2 : δ * k n * (σ * L n) = δ * (σ * ((k n : ℝ) * L n)) := by ring
    rw [e1]
    linarith
  have hρ : √((k n : ℝ) / L n) * R = k n := by
    rw [hRdef, ← Real.sqrt_mul (div_nonneg (by linarith) hLpos.le)]
    have e1 : (k n : ℝ) / L n * (k n * L n) = (k n : ℝ) ^ 2 := by field_simp
    rw [e1, Real.sqrt_sq (by linarith)]
  have h2core : (k n : ℝ) ≤ √((k n : ℝ) / L n) / lam * q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    have h6 := mul_le_mul_of_nonneg_left hq1.le (Real.sqrt_nonneg ((k n : ℝ) / L n))
    have e1 : √((k n : ℝ) / L n) * (lam * R) = (√((k n : ℝ) / L n) * R) * lam := by ring
    rw [e1, hρ] at h6
    exact h6
  have hkq : (k n : ℝ) ≤ q := by
    have h7 : √((k n : ℝ) / L n) * R ≤ lam * R := mul_le_mul_of_nonneg_right h4.le hR.le
    rw [hρ] at h7
    linarith
  have hcore := sqrt_mul_le_card_of_row_ineq (N := (B n).card) (k := k n) (L := L n) (q := q)
    (s := S.card) (ℓ := ℓ) (lam := lam) (μ := μ) (σ := σ) (c' := c')
    (ε₁ := δ / (2 * e * lam * σ)) (ε₂ := √((k n : ℝ) / L n) / lam) (R := R) hR hR2 hlam hq1 hq2
    hqR hk1 hkq hLpos.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hin h1core h2core
    (div_nonneg hδ0 hden.le) (div_nonneg (Real.sqrt_nonneg _) hlam.le) hdn hc'
  calc c * √((B n).card : ℝ)
      ≤ √σ * (c' - (δ / (2 * e * lam * σ) + √((k n : ℝ) / L n) / lam / 2) / lam) *
          √((B n).card : ℝ) := mul_le_mul_of_nonneg_right h5.le (Real.sqrt_nonneg _)
    _ = √σ * √((B n).card : ℝ) *
          (c' - (δ / (2 * e * lam * σ) + √((k n : ℝ) / L n) / lam / 2) / lam) := by ring
    _ ≤ S.card := hcore

/-- **Chebyshev's bounds on a window, asymptotically.** For `μ > 2` the primes of `(y, μ y]`
have weight `θ (μ y) - θ y ≥ ((μ - 2) log 2 / 2) y` for all large `y`. -/
theorem eventually_theta_window {μ : ℝ} (hμ : 2 < μ) :
    ∀ᶠ y : ℝ in atTop, (μ - 2) * Real.log 2 / 2 * y ≤ θ (μ * y) - θ y := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ0 : 0 < μ := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (μ - 2) * Real.log 2 / 2 := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos (mul_pos (by linarith) hl2) two_pos
  obtain ⟨T, hT⟩ : ∃ T, T = max 1 (15 * μ / a) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact le_max_left _ _
  have hT2 : 15 * μ / a ≤ T := by
    rw [hT]
    exact le_max_right _ _
  filter_upwards [eventually_ge_atTop (T ^ 4 / μ), eventually_ge_atTop 1] with y hy hy1
  have hz4 : T ^ 4 ≤ μ * y := by
    rw [div_le_iff₀ hμ0] at hy
    linarith
  have hz1 : 1 ≤ μ * y := le_trans (one_le_pow₀ hT1) hz4
  have hz0 : 0 < μ * y := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = √√(μ * y) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact Real.sqrt_nonneg _
  have hu2 : u ^ 2 = √(μ * y) := by
    rw [hu]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = μ * y := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = μ * y := by rw [hu2]; exact Real.sq_sqrt hz0.le
  have huT : T ≤ u := by
    by_contra hcon
    rw [not_le] at hcon
    have : u ^ 4 < T ^ 4 := pow_lt_pow_left₀ hcon hu0 (by norm_num)
    linarith
  have hu1 : 1 ≤ u := le_trans hT1 huT
  have hupos : 0 < u := by linarith
  have hlogz : Real.log (μ * y) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hupos
    push_cast
    linarith
  have hlogz0 : 0 ≤ Real.log (μ * y) := Real.log_nonneg hz1
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogz2 : Real.log (μ * y + 2) ≤ 2 + 4 * u := by
    have h1 : Real.log (μ * y + 2) ≤ Real.log (3 * (μ * y)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hz0.ne'] at h1
    linarith
  have hprod : √(μ * y) * Real.log (μ * y) ≤ u ^ 2 * (4 * u) := by
    rw [← hu2]
    exact mul_le_mul_of_nonneg_left hlogz (by positivity)
  have hge := Erdos530RowChebyshev.theta_sub_theta_ge hy1 (by linarith : (1 : ℝ) ≤ μ)
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hu13 : u ≤ u ^ 3 := by
    have : u * 1 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu1) hu0
    calc u = u * 1 := by ring
      _ ≤ u * u ^ 2 := this
      _ = u ^ 3 := by ring
  have hay : 15 * u ^ 3 ≤ a * y := by
    have h2 : 15 * μ ≤ a * u := by
      rw [div_le_iff₀ ha0] at hT2
      have := mul_le_mul_of_nonneg_left huT ha0.le
      linarith
    have h3 : 15 * μ * u ^ 3 ≤ a * u * u ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : a * u * u ^ 3 = μ * (a * y) := by
      calc a * u * u ^ 3 = a * u ^ 4 := by ring
        _ = a * (μ * y) := by rw [hu4]
        _ = μ * (a * y) := by ring
    rw [h4] at h3
    have h5 : μ * (15 * u ^ 3) ≤ μ * (a * y) := by linarith
    exact le_of_mul_le_mul_left h5 hμ0
  have e1 : (μ - 2) * Real.log 2 * y = 2 * (a * y) := by
    rw [ha]
    ring
  have e2 : 2 * √(μ * y) * Real.log (μ * y) = 2 * (√(μ * y) * Real.log (μ * y)) := by ring
  have e3 : u ^ 2 * (4 * u) = 4 * u ^ 3 := by ring
  rw [e1, e2] at hge
  rw [e3] at hprod
  linarith

/-- The row coefficient `f t = (1 - 1/(2t²))/t`: inequality (3) at a prime `q = t √(kL)` gives
`s(A)/√N ≥ √σ f(t) - o(1)`. -/
noncomputable def rowCoeff (t : ℝ) : ℝ := (1 - 1 / (2 * t ^ 2)) / t

theorem rowCoeff_eq {t : ℝ} (ht : 0 < t) : rowCoeff t = (2 * t ^ 2 - 1) / (2 * t ^ 3) := by
  unfold rowCoeff
  field_simp

/-- `rowCoeff` increases up to `t² = 3/2`. -/
theorem rowCoeff_le_of_sq_le {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t ^ 2 ≤ 3 / 2) :
    rowCoeff a ≤ rowCoeff t := by
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  rw [rowCoeff_eq ha, rowCoeff_eq ht0, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ t - a := by linarith
  have h2 : 0 ≤ t ^ 2 + a * t + a ^ 2 - 2 * a ^ 2 * t ^ 2 := by
    have h3 : a ^ 2 * (2 * t ^ 2) ≤ a ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
    have h4 : a * a ≤ a * t := mul_le_mul_of_nonneg_left hat ha.le
    have h5 : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha.le hat 2
    have e1 : 2 * a ^ 2 * t ^ 2 = a ^ 2 * (2 * t ^ 2) := by ring
    have e2 : a * a = a ^ 2 := by ring
    rw [e1]
    rw [e2] at h4
    linarith
  have h6 := mul_nonneg h1 h2
  have e : (2 * t ^ 2 - 1) * (2 * a ^ 3) - (2 * a ^ 2 - 1) * (2 * t ^ 3) =
      2 * ((t - a) * (t ^ 2 + a * t + a ^ 2 - 2 * a ^ 2 * t ^ 2)) := by ring
  linarith

/-- `rowCoeff` decreases from `t² = 3/2` on. -/
theorem rowCoeff_le_of_le_sq {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) (ht2 : 3 / 2 ≤ t ^ 2) :
    rowCoeff b ≤ rowCoeff t := by
  have hb0 : 0 < b := lt_of_lt_of_le ht htb
  rw [rowCoeff_eq hb0, rowCoeff_eq ht, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ b - t := by linarith
  have h2 : 0 ≤ 2 * b ^ 2 * t ^ 2 - (b ^ 2 + b * t + t ^ 2) := by
    have h3 : b ^ 2 * 3 ≤ b ^ 2 * (2 * t ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
    have h4 : b * t ≤ b * b := mul_le_mul_of_nonneg_left htb hb0.le
    have h5 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht.le htb 2
    have e1 : 2 * b ^ 2 * t ^ 2 = b ^ 2 * (2 * t ^ 2) := by ring
    have e2 : b * b = b ^ 2 := by ring
    rw [e1]
    rw [e2] at h4
    linarith
  have h6 := mul_nonneg h1 h2
  have e : (2 * t ^ 2 - 1) * (2 * b ^ 3) - (2 * b ^ 2 - 1) * (2 * t ^ 3) =
      2 * ((b - t) * (2 * b ^ 2 * t ^ 2 - (b ^ 2 + b * t + t ^ 2))) := by ring
  linarith

/-- On an interval `rowCoeff` is at least its smaller endpoint value. -/
theorem min_rowCoeff_le {a t b : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    min (rowCoeff a) (rowCoeff b) ≤ rowCoeff t := by
  rcases le_total (t ^ 2) (3 / 2) with h | h
  · exact (min_le_left _ _).trans (rowCoeff_le_of_sq_le ha hat h)
  · exact (min_le_right _ _).trans (rowCoeff_le_of_le_sq (lt_of_lt_of_le ha hat) htb h)

theorem rowCoeff_sqrt14_div_four : rowCoeff (√14 / 4) = 6 * √14 / 49 := by
  have hs0 : 0 < √(14 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [rowCoeff_eq (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-3 / 16 * √14 ^ 2 + 7 / 2) * hs2

theorem rowCoeff_two_mul_sqrt14_div_four : rowCoeff (2 * (√14 / 4)) = 6 * √14 / 49 := by
  have hs0 : 0 < √(14 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [rowCoeff_eq (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-3 / 2 * √14 ^ 2 + 7 / 2) * hs2

/-- **Rows without the prime number theorem, asymptotically: display (4′).** Let `B n` have row
coordinates `(x n, j n)` with `k n ≥ 2` integer labels of differences at most `D n` and offsets
below `L n`, with `k L → ∞`, `k / L → 0`, `k log D / √(k L) → 0` and eventually `|B| ≥ σ k L`.
Then for every `c < (6 √14 / 49) √σ`, eventually `B n` has a Sidon subset of size at least
`c √|B n|`. No unproved input: the primes come from Chebyshev's bounds. -/
theorem eventually_sidon_rows_chebyshev {α : Type*} [AddCommMonoid α]
    (B : ℕ → Finset α) (x : ℕ → α → ℤ) (j : ℕ → α → ℕ) (k L D : ℕ → ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hkdef : ∀ n, k n = ((B n).image (x n)).card)
    (hD : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n b - x n a ≤ (D n : ℤ))
    (hj : ∀ n, ∀ a ∈ B n, j n a < L n)
    (hinj : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n a = x n b → j n a = j n b → a = b)
    (hsum : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
      x n a + x n b = x n c + x n d ∧ j n a + j n b = j n c + j n d)
    (hdens : ∀ᶠ n in atTop, σ * ((k n : ℝ) * L n) ≤ (B n).card)
    (hkL : Tendsto (fun n => (k n : ℝ) * L n) atTop atTop)
    (hratio : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 0))
    (hlog : Tendsto (fun n => (k n : ℝ) * Real.log (D n) / √((k n : ℝ) * L n)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    {c : ℝ} (hc : c < √σ * (6 * √14 / 49)) :
    ∀ᶠ n in atTop, ∃ S ⊆ B n, IsSidon (S : Set α) ∧ c * √((B n).card : ℝ) ≤ S.card := by
  have hs0 : 0 < √(14 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : √(14 : ℝ) ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hlam : 0 < √(14 : ℝ) / 4 := by positivity
  have hcont : ContinuousAt (fun μ : ℝ =>
      √σ * ((1 - 1 / (2 * (μ * (√14 / 4)) ^ 2)) / (μ * (√14 / 4)))) 2 := by
    have h2 : (2 : ℝ) * (√14 / 4) ≠ 0 := by positivity
    have h3 : 2 * ((2 : ℝ) * (√14 / 4)) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hev : ∀ᶠ μ in 𝓝 (2 : ℝ), c < √σ * rowCoeff (μ * (√14 / 4)) :=
    hcont.eventually (lt_mem_nhds (by
      show c < √σ * rowCoeff (2 * (√14 / 4))
      rw [rowCoeff_two_mul_sqrt14_div_four]
      exact hc))
  obtain ⟨μ, hμc, hμ2⟩ : ∃ μ, c < √σ * rowCoeff (μ * (√14 / 4)) ∧ 2 < μ := by
    have hev' : ∀ᶠ μ in 𝓝[>] (2 : ℝ), c < √σ * rowCoeff (μ * (√14 / 4)) :=
      hev.filter_mono nhdsWithin_le_nhds
    have hgt : ∀ᶠ μ in 𝓝[>] (2 : ℝ), 2 < μ := self_mem_nhdsWithin
    exact (hev'.and hgt).exists
  have hmono : rowCoeff (μ * (√14 / 4)) ≤ rowCoeff (√14 / 4) := by
    rw [rowCoeff_sqrt14_div_four, ← rowCoeff_two_mul_sqrt14_div_four]
    refine rowCoeff_le_of_le_sq (by positivity) (mul_le_mul_of_nonneg_right hμ2.le hlam.le) ?_
    have e1 : (2 * (√(14 : ℝ) / 4)) ^ 2 = √14 ^ 2 / 4 := by ring
    rw [e1, hs2]
    norm_num
  have hk₀ : (1 : ℝ) < (√14 / 4) ^ 2 * ((2 : ℕ) : ℝ) := by
    rw [div_pow, hs2]
    norm_num
  have he : 0 < (μ - 2) * Real.log 2 / 2 :=
    div_pos (mul_pos (by linarith) (Real.log_pos one_lt_two)) two_pos
  exact eventually_sidon_rows_of_window B x j k L D hkdef hD hj hinj hsum (√14 / 4) μ
    ((μ - 2) * Real.log 2 / 2) σ (rowCoeff (μ * (√14 / 4))) hlam he hσ
    (eventually_theta_window hμ2)
    (fun t h1 h2 => by
      have h := min_rowCoeff_le hlam h1 h2
      rwa [min_eq_right hmono] at h)
    2 hk₀ hk hdens hkL hratio hlog c hμc

theorem rowCoeff_sqrt6_div_two : rowCoeff (√6 / 2) = 2 * √6 / 9 := by
  have hs0 : 0 < √(6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [rowCoeff_eq (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-1 / 2 * √6 ^ 2 + 3 / 2) * hs2

/-- **The asymptotic (4) of Theorem 2, conditional on primes in short windows.** Assume that for
every `μ > 1` the primes of `(y, μ y]` have weight `θ (μ y) - θ y ≥ e y` for some `e > 0` and all
large `y` (a consequence of the prime number theorem, which is NOT proved here). Let `B n` have
row coordinates with `k n ≥ 1` integer labels of differences at most `D n` and offsets below
`L n`, with `k L → ∞`, `k / L → 0`, `k log D / √(k L) → 0` and eventually `|B| ≥ σ k L`. Then for
every `c < (2 √6 / 9) √σ = c₀ √(2σ)`, eventually `B n` has a Sidon subset of size at least
`c √|B n|`. -/
theorem eventually_sidon_rows_of_short_windows {α : Type*} [AddCommMonoid α]
    (hprimes : ∀ μ > (1 : ℝ), ∃ e > (0 : ℝ), ∀ᶠ y : ℝ in atTop, e * y ≤ θ (μ * y) - θ y)
    (B : ℕ → Finset α) (x : ℕ → α → ℤ) (j : ℕ → α → ℕ) (k L D : ℕ → ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hkdef : ∀ n, k n = ((B n).image (x n)).card)
    (hD : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n b - x n a ≤ (D n : ℤ))
    (hj : ∀ n, ∀ a ∈ B n, j n a < L n)
    (hinj : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n a = x n b → j n a = j n b → a = b)
    (hsum : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
      x n a + x n b = x n c + x n d ∧ j n a + j n b = j n c + j n d)
    (hdens : ∀ᶠ n in atTop, σ * ((k n : ℝ) * L n) ≤ (B n).card)
    (hkL : Tendsto (fun n => (k n : ℝ) * L n) atTop atTop)
    (hratio : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 0))
    (hlog : Tendsto (fun n => (k n : ℝ) * Real.log (D n) / √((k n : ℝ) * L n)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    {c : ℝ} (hc : c < √σ * (2 * √6 / 9)) :
    ∀ᶠ n in atTop, ∃ S ⊆ B n, IsSidon (S : Set α) ∧ c * √((B n).card : ℝ) ≤ S.card := by
  have hs0 : 0 < √(6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcont : ContinuousAt (fun μ : ℝ =>
      √σ * ((1 - 1 / (2 * (√6 / 2 / μ) ^ 2)) / (√6 / 2 / μ))) 1 := by
    have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
    have h2 : √(6 : ℝ) / 2 / 1 ≠ 0 := by positivity
    have h3 : 2 * (√(6 : ℝ) / 2 / 1) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hev : ∀ᶠ μ in 𝓝 (1 : ℝ), c < √σ * rowCoeff (√6 / 2 / μ) :=
    hcont.eventually (lt_mem_nhds (by
      show c < √σ * rowCoeff (√6 / 2 / 1)
      rw [div_one, rowCoeff_sqrt6_div_two]
      exact hc))
  obtain ⟨μ, ⟨hμc, hμ65⟩, hμ1⟩ :
      ∃ μ, (c < √σ * rowCoeff (√6 / 2 / μ) ∧ μ < 6 / 5) ∧ 1 < μ := by
    have hev' : ∀ᶠ μ in 𝓝[>] (1 : ℝ), c < √σ * rowCoeff (√6 / 2 / μ) :=
      hev.filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ μ in 𝓝[>] (1 : ℝ), μ < 6 / 5 :=
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 6 / 5)).filter_mono nhdsWithin_le_nhds
    have hgt : ∀ᶠ μ in 𝓝[>] (1 : ℝ), 1 < μ := self_mem_nhdsWithin
    exact ((hev'.and hlt).and hgt).exists
  have hμ0 : 0 < μ := by linarith
  have hlam : 0 < √(6 : ℝ) / 2 / μ := by positivity
  have htop : μ * (√(6 : ℝ) / 2 / μ) = √6 / 2 := by field_simp
  have hmono : rowCoeff (√6 / 2 / μ) ≤ rowCoeff (μ * (√6 / 2 / μ)) := by
    refine rowCoeff_le_of_sq_le hlam ?_ ?_
    · rw [htop, div_le_iff₀ hμ0]
      have : 0 < √(6 : ℝ) / 2 := by positivity
      nlinarith
    · rw [htop, div_pow, hs2]
      norm_num
  have hk₀ : (1 : ℝ) < (√6 / 2 / μ) ^ 2 * ((1 : ℕ) : ℝ) := by
    rw [div_pow, div_pow, hs2, Nat.cast_one, mul_one, lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨e, he, hwin⟩ := hprimes μ hμ1
  exact eventually_sidon_rows_of_window B x j k L D hkdef hD hj hinj hsum (√6 / 2 / μ) μ e σ
    (rowCoeff (√6 / 2 / μ)) hlam he hσ hwin
    (fun t h1 h2 => by
      have h := min_rowCoeff_le hlam h1 h2
      rwa [min_eq_left hmono] at h)
    1 hk₀ hk hdens hkL hratio hlog c hμc

end ErdosSwarm.Erdos530RowAsymptotic
