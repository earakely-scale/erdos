import ErdosSwarm.Erdos530RowPrime
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rows in Erdős problem 530 without the prime number theorem

The note `experiments/erdos530/lower-middle-energy/NOTES.md`, §2, chooses the prime of
inequality (3) among the primes of `[Q, (1 + η) Q]` and counts them by the prime number theorem.
This file replaces that count by Chebyshev's bounds, which are in Mathlib: with
`θ x = ∑_{p ≤ x} log p` (`Chebyshev.theta`),

`θ (μ x) - θ x ≥ (μ - 2) * log 2 * x - log 2 - log (μ x + 2) - 2 * √(μ x) * log (μ x)`

(`theta_sub_theta_ge`, from `Chebyshev.theta_ge'` and `Chebyshev.theta_le_log4_mul_x`), which is
of order `x` for every fixed `μ > 2`. Display (5) (`Erdos530RowPrime.sum_lost_rows_mul_log_le`)
then gives a prime `q ∈ (Q₁, Q₂]` losing `ℓ` rows with `ℓ * (θ Q₂ - θ Q₁) ≤ (k choose 2) * log D`
(`exists_prime_lost_rows_mul_sum_log_le`), and inequality (3) at that prime is
`exists_prime_sidon_subset_of_int_rows_theta`; `exists_prime_sidon_subset_of_int_rows_chebyshev`
is the same with `Q₂ = μ Q₁` and the explicit lower bound in place of `θ Q₂ - θ Q₁`.

Everything in this file is a finite inequality with no unproved input. Not in this file: the
asymptotic evaluation, which is Lean-checked in `ErdosSwarm/Erdos530RowAsymptotic.lean` (for
`k log D = o(√(kL))` and `k = o(L)` the window `(λ₀ √(kL), μ λ₀ √(kL)]` with `λ₀² = 7/8` and
`μ ↓ 2` gives the coefficient `6 √14 / 49 · √σ`, with no unproved input; the sharper coefficient
`c₀ √(2σ)` of (4) is proved there only conditionally on a hypothesis about primes in
`(y, μ y]` for every `μ > 1`, a consequence of the prime number theorem, which is not proved in
this repository). The integer model for real labels is in `Erdos530IntegerKernel`, and the
estimates for real row labels are in `Erdos530RealRows`.
-/

namespace ErdosSwarm.Erdos530RowChebyshev

open Finset Chebyshev

/-- `θ y - θ x` is the sum of `log q` over the primes `q` with `⌊x⌋ < q ≤ ⌊y⌋`. -/
theorem theta_sub_theta_eq_sum {x y : ℝ} (hxy : x ≤ y) :
    θ y - θ x = ∑ q ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log q := by
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  unfold Chebyshev.theta
  rw [sum_filter, sum_filter, sum_filter, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  ring

/-- Chebyshev's bounds for the primes of `(x, μ x]`:
`θ (μ x) - θ x ≥ (μ - 2) * log 2 * x - log 2 - log (μ x + 2) - 2 * √(μ x) * log (μ x)`. -/
theorem theta_sub_theta_ge {x μ : ℝ} (hx : 1 ≤ x) (hμ : 1 ≤ μ) :
    (μ - 2) * Real.log 2 * x - Real.log 2 - Real.log (μ * x + 2) -
      2 * √(μ * x) * Real.log (μ * x) ≤ θ (μ * x) - θ x := by
  have h1 : 1 ≤ μ * x := by nlinarith
  have hge := theta_ge' h1
  have hle := theta_le_log4_mul_x (x := x) (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hle
  linarith

/-- Display (5) with the weights summed: some prime of the nonempty set `Q` loses `ℓ` row labels
with `ℓ * ∑_{q ∈ Q} log q ≤ (|X| choose 2) * log D`. -/
theorem exists_prime_lost_rows_mul_sum_log_le (X : Finset ℤ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hne : Q.Nonempty) (D : ℕ)
    (hD : ∀ x ∈ X, ∀ y ∈ X, y - x ≤ (D : ℤ)) :
    ∃ q ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) *
      (∑ q' ∈ Q, Real.log q') ≤ (X.card.choose 2 : ℝ) * Real.log D := by
  classical
  have h := Erdos530RowPrime.sum_lost_rows_mul_log_le X Q hQ D hD
  obtain ⟨q, hq, hmin⟩ := exists_min_image Q
    (fun q : ℕ => (X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) hne
  refine ⟨q, hq, le_trans ?_ h⟩
  rw [mul_sum]
  exact sum_le_sum fun q' hq' =>
    mul_le_mul_of_nonneg_right (hmin q' hq') (Real.log_natCast_nonneg q')

/-- **Inequality (3) at a prime of a window, weighted by Chebyshev's `θ`.** Let `B` have row
coordinates `(x, j)` with integer labels of differences at most `D` and offsets below `L`, and let
`1 ≤ Q₁` with `L ≤ Q₁ * (Q₁ - 1)` and `θ Q₁ < θ Q₂`. Then some prime `Q₁ < q ≤ Q₂` loses `ℓ` rows
with `ℓ * (θ Q₂ - θ Q₁) ≤ (k choose 2) * log D`, and `B` has a Sidon subset `S` with
`2 * q * (q - 1) * (N - ℓ * L) ≤ 2 * q ^ 2 * (q - 1) * |S| + N * (k - 1) * (L + q - 2)`. -/
theorem exists_prime_sidon_subset_of_int_rows_theta {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (Q₁ Q₂ : ℝ) (hQ₁ : 1 ≤ Q₁)
    (hL : (L : ℝ) ≤ Q₁ * (Q₁ - 1)) (hθ : θ Q₁ < θ Q₂)
    (D : ℕ) (hD : ∀ a ∈ B, ∀ b ∈ B, x b - x a ≤ (D : ℤ))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ q : ℕ, q.Prime ∧ Q₁ < q ∧ (q : ℝ) ≤ Q₂ ∧ ∃ ℓ : ℕ,
      (ℓ : ℝ) * (θ Q₂ - θ Q₁) ≤ ((B.image x).card.choose 2 : ℝ) * Real.log D ∧
      ∃ S ⊆ B, IsSidon (S : Set α) ∧
        2 * q * (q - 1) * (B.card - ℓ * L) ≤
          2 * q ^ 2 * (q - 1) * S.card + B.card * ((B.image x).card - 1) * (L + q - 2) := by
  classical
  have hle : Q₁ ≤ Q₂ := by
    by_contra hcon
    exact absurd (theta_mono (le_of_not_ge hcon)) (not_le.mpr hθ)
  have hsumQ : θ Q₂ - θ Q₁ = ∑ q ∈ (Ioc ⌊Q₁⌋₊ ⌊Q₂⌋₊).filter Nat.Prime, Real.log q :=
    theta_sub_theta_eq_sum hle
  have hQp : ∀ q ∈ (Ioc ⌊Q₁⌋₊ ⌊Q₂⌋₊).filter Nat.Prime, q.Prime := fun q hq => (mem_filter.mp hq).2
  have hne : ((Ioc ⌊Q₁⌋₊ ⌊Q₂⌋₊).filter Nat.Prime).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hsumQ
    linarith
  obtain ⟨q, hq, hlost⟩ := exists_prime_lost_rows_mul_sum_log_le (B.image x) _ hQp hne D (by
    intro m hm n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hn
    exact hD a ha b hb)
  have hqm := mem_filter.mp hq
  have hq1 : Q₁ < q := (Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hqm.1).1
  have hq2 : (q : ℝ) ≤ Q₂ := (Nat.le_floor_iff (by linarith)).mp (mem_Ioc.mp hqm.1).2
  have : Fact q.Prime := ⟨hqm.2⟩
  have hLq : L ≤ q * (q - 1) := by
    have hqpos : 1 ≤ q := hqm.2.one_lt.le
    have h1 : (L : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
    have h2 : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hqpos, Nat.cast_one]
    rw [← h2] at h1
    exact_mod_cast h1
  refine ⟨q, hqm.2, hq1, hq2,
    (B.image x).card - ((B.image x).image fun n : ℤ => n % (q : ℤ)).card, ?_,
    Erdos530RowPrime.exists_sidon_subset_of_int_rows_mod B x j L hLq hj hinj hsum⟩
  rw [hsumQ, Nat.cast_sub card_image_le]
  exact hlost

/-- **Rows without the prime number theorem (finite form).** For `1 ≤ Q₁`, `1 ≤ μ`,
`L ≤ Q₁ * (Q₁ - 1)` and
`E = (μ - 2) * log 2 * Q₁ - log 2 - log (μ Q₁ + 2) - 2 * √(μ Q₁) * log (μ Q₁) > 0`, some prime
`Q₁ < q ≤ μ Q₁` loses `ℓ` rows with `ℓ * E ≤ (k choose 2) * log D`, and `B` has a Sidon subset `S`
with `2 * q * (q - 1) * (N - ℓ * L) ≤ 2 * q ^ 2 * (q - 1) * |S| + N * (k - 1) * (L + q - 2)`. -/
theorem exists_prime_sidon_subset_of_int_rows_chebyshev {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (Q₁ μ : ℝ) (hQ₁ : 1 ≤ Q₁) (hμ : 1 ≤ μ)
    (hL : (L : ℝ) ≤ Q₁ * (Q₁ - 1))
    (hE : 0 < (μ - 2) * Real.log 2 * Q₁ - Real.log 2 - Real.log (μ * Q₁ + 2) -
      2 * √(μ * Q₁) * Real.log (μ * Q₁))
    (D : ℕ) (hD : ∀ a ∈ B, ∀ b ∈ B, x b - x a ≤ (D : ℤ))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ q : ℕ, q.Prime ∧ Q₁ < q ∧ (q : ℝ) ≤ μ * Q₁ ∧ ∃ ℓ : ℕ,
      (ℓ : ℝ) * ((μ - 2) * Real.log 2 * Q₁ - Real.log 2 - Real.log (μ * Q₁ + 2) -
        2 * √(μ * Q₁) * Real.log (μ * Q₁)) ≤ ((B.image x).card.choose 2 : ℝ) * Real.log D ∧
      ∃ S ⊆ B, IsSidon (S : Set α) ∧
        2 * q * (q - 1) * (B.card - ℓ * L) ≤
          2 * q ^ 2 * (q - 1) * S.card + B.card * ((B.image x).card - 1) * (L + q - 2) := by
  have hge := theta_sub_theta_ge hQ₁ hμ
  obtain ⟨q, hqp, hq1, hq2, ℓ, hℓ, hS⟩ :=
    exists_prime_sidon_subset_of_int_rows_theta B x j L Q₁ (μ * Q₁) hQ₁ hL (by linarith) D hD hj
      hinj hsum
  exact ⟨q, hqp, hq1, hq2, ℓ,
    (mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg ℓ)).trans hℓ, hS⟩

/-- A numerical instance of the window weight: for the primes of `(10^6, 3 * 10^6]` the explicit
lower bound of `theta_sub_theta_ge` is at least `600000`. -/
theorem window_weight_example : (600000 : ℝ) ≤
    ((3 : ℝ) - 2) * Real.log 2 * 10 ^ 6 - Real.log 2 - Real.log (3 * 10 ^ 6 + 2) -
      2 * √(3 * 10 ^ 6) * Real.log (3 * 10 ^ 6) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have h22 : Real.log ((2 : ℝ) ^ 22) = 22 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have ha : Real.log ((3 : ℝ) * 10 ^ 6 + 2) ≤ 22 * Real.log 2 := by
    rw [← h22]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hb : Real.log ((3 : ℝ) * 10 ^ 6) ≤ 22 * Real.log 2 := by
    rw [← h22]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hb0 : 0 ≤ Real.log ((3 : ℝ) * 10 ^ 6) := Real.log_nonneg (by norm_num)
  have hs : √((3 : ℝ) * 10 ^ 6) ≤ 1733 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs0 : 0 ≤ √((3 : ℝ) * 10 ^ 6) := Real.sqrt_nonneg _
  have hprod := mul_le_mul hs hb hb0 (by norm_num : (0 : ℝ) ≤ 1733)
  nlinarith

/-- An unconditional instance in which no row is lost: every set with row coordinates, at most
`100` integer row labels of differences at most `10^9` and offsets below `L ≤ 10^11` satisfies
inequality (3) at some prime `10^6 < q ≤ 3 * 10^6`. -/
theorem exists_prime_sidon_subset_of_hundred_int_rows {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ 10 ^ 11)
    (hk : (B.image x).card ≤ 100)
    (hD : ∀ a ∈ B, ∀ b ∈ B, x b - x a ≤ ((10 ^ 9 : ℕ) : ℤ))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ q : ℕ, q.Prime ∧ 10 ^ 6 < q ∧ q ≤ 3 * 10 ^ 6 ∧ ∃ S ⊆ B, IsSidon (S : Set α) ∧
      2 * q * (q - 1) * B.card ≤
        2 * q ^ 2 * (q - 1) * S.card + B.card * ((B.image x).card - 1) * (L + q - 2) := by
  have hE := window_weight_example
  have hLr : (L : ℝ) ≤ (10 : ℝ) ^ 6 * ((10 : ℝ) ^ 6 - 1) := by
    have : (L : ℝ) ≤ 10 ^ 11 := by exact_mod_cast hL
    norm_num at this ⊢
    linarith
  obtain ⟨q, hqp, hq1, hq2, ℓ, hℓ, S, hSB, hS, hineq⟩ :=
    exists_prime_sidon_subset_of_int_rows_chebyshev B x j L (10 ^ 6) 3 (by norm_num) (by norm_num)
      hLr (by linarith) (10 ^ 9) hD hj hinj hsum
  have hchoose : ((B.image x).card.choose 2 : ℝ) ≤ 4950 := by
    have := Nat.choose_le_choose 2 hk
    have h100 : Nat.choose 100 2 = 4950 := by decide
    rw [h100] at this
    exact_mod_cast this
  have hlogD : Real.log ((10 ^ 9 : ℕ) : ℝ) ≤ 30 * Real.log 2 := by
    have h30 : Real.log ((2 : ℝ) ^ 30) = 30 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    rw [← h30]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlogD0 : 0 ≤ Real.log ((10 ^ 9 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have l2 := Real.log_two_lt_d9
  have hℓ0 : ℓ = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have hprod := mul_le_mul hchoose hlogD hlogD0 (by norm_num : (0 : ℝ) ≤ 4950)
    nlinarith
  subst hℓ0
  refine ⟨q, hqp, by exact_mod_cast hq1, by exact_mod_cast hq2, S, hSB, hS, ?_⟩
  simpa using hineq

end ErdosSwarm.Erdos530RowChebyshev
