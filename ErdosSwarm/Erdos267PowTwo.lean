import FormalConjectures.ErdosProblems.«267»

/-!
# Erdős #267: `∑ 1 / F(2^k)` is irrational (Millin's series)

Formal Conjectures states `erdos_267.variants.specialization_pow_two`:
`Irrational (∑' k, 1 / F(2^k))`. We compute the sum: it is `4 - φ = (7 - √5)/2`.

* `cassini`: `F(n) F(n+2) - F(n+1)² = (-1)^(n+1)` (over `ℤ`).
* `ratio_sub_ratio`: for odd `k`, `F(k)/F(k+1) - F(2k+1)/F(2k+2) = 1/F(2k+2)`
  (`F(2k+1) = F(k)² + F(k+1)²`, `F(2k+2) = F(k+1)(F(k) + F(k+2))` and Cassini).
* `partial_sum`: `∑_{k ≤ N+1} 1/F(2^k) = 3 - F(2^(N+1) - 1)/F(2^(N+1))`, by telescoping with
  `k = 2^(N+1) - 1`.
* `abs_ratio_sub_le`: `|F(k)/F(k+1) - φ⁻¹| ≤ |ψ|^k`, from `F(k+1) - φ F(k) = ψ^k`.
* `hasSum_inv_fib_two_pow`: the sum is `3 - φ⁻¹ = 4 - φ`, irrational by `goldenRatio_irrational`.
-/

namespace ErdosSwarm.Erdos267

open Filter Topology Finset Real goldenRatio

/-- Cassini's identity, in the form used below. -/
theorem cassini (n : ℕ) :
    (Nat.fib n : ℤ) * Nat.fib (n + 2) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h3 : (Nat.fib (n + 1 + 2) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [h3, show n + 1 + 1 = n + 2 by ring, pow_succ]
    linear_combination (-1 : ℤ) * ih - (Nat.fib (n + 2) : ℤ) * h2

/-- For odd `k`: `F(k) F(2k+2) = F(2k+1) F(k+1) + F(k+1)`. -/
theorem fib_cross (k : ℕ) (hk : Odd k) :
    (Nat.fib k : ℝ) * Nat.fib (2 * k + 2) =
      (Nat.fib (2 * k + 1) : ℝ) * Nat.fib (k + 1) + Nat.fib (k + 1) := by
  have h1 : Nat.fib (2 * k + 1) = Nat.fib k * Nat.fib k + Nat.fib (k + 1) * Nat.fib (k + 1) := by
    rw [show 2 * k + 1 = k + k + 1 by ring, Nat.fib_add]
  have h2 : Nat.fib (2 * k + 2) =
      Nat.fib k * Nat.fib (k + 1) + Nat.fib (k + 1) * Nat.fib (k + 2) := by
    rw [show 2 * k + 2 = k + (k + 1) + 1 by ring, Nat.fib_add]
  have hc := cassini k
  rw [hk.add_one.neg_one_pow] at hc
  have hcR : (Nat.fib k : ℝ) * Nat.fib (k + 2) - (Nat.fib (k + 1) : ℝ) ^ 2 = 1 := by
    exact_mod_cast hc
  rw [h1, h2]
  push_cast
  linear_combination (Nat.fib (k + 1) : ℝ) * hcR

/-- For odd `k`: `F(k)/F(k+1) - F(2k+1)/F(2k+2) = 1/F(2k+2)`. -/
theorem ratio_sub_ratio (k : ℕ) (hk : Odd k) :
    (Nat.fib k : ℝ) / Nat.fib (k + 1) - (Nat.fib (2 * k + 1) : ℝ) / Nat.fib (2 * k + 2) =
      1 / Nat.fib (2 * k + 2) := by
  have h1 : (Nat.fib (k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos k)).ne'
  have h2 : (Nat.fib (2 * k + 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos _)).ne'
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h2]
  have := fib_cross k hk
  linear_combination (Nat.fib (2 * k + 2) : ℝ) * this

/-- The ratio `F(m - 1) / F(m)`. -/
noncomputable def r (m : ℕ) : ℝ := (Nat.fib (m - 1) : ℝ) / Nat.fib m

/-- The partial sums: `∑_{k < N+2} 1/F(2^k) = 3 - r(2^(N+1))`. -/
theorem partial_sum (N : ℕ) :
    ∑ k ∈ range (N + 2), (1 : ℝ) / Nat.fib (2 ^ k) = 3 - r (2 ^ (N + 1)) := by
  induction N with
  | zero => norm_num [r, Finset.sum_range_succ]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    set k := 2 ^ (N + 1) - 1 with hk
    have hpos : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    have hkodd : Odd k := by
      refine ⟨2 ^ N - 1, ?_⟩
      have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      rw [hk, pow_succ]; omega
    have e1 : 2 ^ (N + 1) = k + 1 := by omega
    have e2 : 2 ^ (N + 1 + 1) = 2 * k + 2 := by rw [pow_succ]; omega
    simp only [r, e1, e2, Nat.add_sub_cancel, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    have := ratio_sub_ratio k hkodd
    linear_combination (-1 : ℝ) * this

/-- `|F(k)/F(k+1) - φ⁻¹| ≤ |ψ|^k`. -/
theorem abs_ratio_sub_le (k : ℕ) :
    |(Nat.fib k : ℝ) / Nat.fib (k + 1) - φ⁻¹| ≤ |ψ| ^ k := by
  have hF : (0 : ℝ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)
  have hF1 : (1 : ℝ) ≤ Nat.fib (k + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.fib_pos.mpr (Nat.succ_pos k))
  have hφ := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have key := fib_succ_sub_goldenRatio_mul_fib k
  have eq : (Nat.fib k : ℝ) / Nat.fib (k + 1) - φ⁻¹ = -(ψ ^ k / (φ * Nat.fib (k + 1))) := by
    rw [← key]
    generalize φ = g at hφ hφ1 ⊢
    field_simp
    ring
  rw [eq, abs_neg, abs_div, abs_pow, abs_of_pos (mul_pos hφ hF)]
  rw [div_le_iff₀ (mul_pos hφ hF)]
  have : (1 : ℝ) ≤ φ * Nat.fib (k + 1) := by nlinarith
  have hp : 0 ≤ |ψ| ^ k := pow_nonneg (abs_nonneg _) k
  nlinarith

/-- `r(2^(N+1)) → φ⁻¹`. -/
theorem tendsto_r : Tendsto (fun N : ℕ => r (2 ^ (N + 1))) atTop (𝓝 φ⁻¹) := by
  have hψ : |ψ| < 1 := by
    rw [abs_lt]; exact ⟨neg_one_lt_goldenConj, goldenConj_neg.trans one_pos⟩
  have h0 : Tendsto (fun N : ℕ => |ψ| ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hψ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h0
  have hk : 2 ^ (N + 1) = (2 ^ (N + 1) - 1) + 1 := by have := Nat.one_le_two_pow (n := N + 1); omega
  rw [Real.norm_eq_abs, r, hk, Nat.add_sub_cancel]
  refine (abs_ratio_sub_le _).trans (pow_le_pow_of_le_one (abs_nonneg _) hψ.le ?_)
  have : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  omega

/-- The series `∑ 1/F(2^k)` sums to `4 - φ = (7 - √5)/2`. -/
theorem hasSum_inv_fib_two_pow :
    HasSum (fun k : ℕ => (1 : ℝ) / Nat.fib (2 ^ k)) (4 - φ) := by
  have hnn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / Nat.fib (2 ^ k) := fun k => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn, ← tendsto_add_atTop_iff_nat 2]
  have hval : (4 : ℝ) - φ = 3 - φ⁻¹ := by rw [inv_goldenRatio, ← one_sub_goldenConj]; ring
  rw [hval]
  simp only [partial_sum]
  exact tendsto_r.const_sub 3

/-- `∑' k, 1/F(2^k) = 4 - φ`. -/
theorem tsum_inv_fib_two_pow : ∑' k : ℕ, (1 : ℝ) / Nat.fib (2 ^ k) = 4 - φ :=
  hasSum_inv_fib_two_pow.tsum_eq

/-- Erdős #267, `variants.specialization_pow_two` (Good; Bicknell–Hoggatt):
`∑ 1/F(2^k)` is irrational. -/
theorem specialization_pow_two :
    type_of% @_root_.Erdos267.erdos_267.variants.specialization_pow_two := by
  show Irrational (∑' k : ℕ, (1 : ℝ) / Nat.fib (2 ^ k))
  rw [tsum_inv_fib_two_pow]
  exact_mod_cast goldenRatio_irrational.natCast_sub 4

end ErdosSwarm.Erdos267
