import ErdosSwarm

/-!
# Fixture for t-62049ad3b6: the Kárteszi bound `f_k(n) ≫_k n log n` (Erdős #588)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos588/karteszi/CheckKarteszi.lean`

Part 1 checks the power-subsequence reduction: its only geometric input is the bound at the
powers `k ^ d`, never a bound for all `n`. Part 2 checks the unconditional Results export
`erdos_588_variants_karteszi`, by `type_of%` and against the literal FC quantifiers, with the
instance `k = 4`.
-/

open Filter

/- ## 1. The power-subsequence reduction -/

/-- Explicit form, for any monotone `f : ℕ → ℕ` and every `n ≥ k`. -/
example {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℕ} (hf : Monotone f)
    (hpow : ∀ d : ℕ, 1 ≤ d → d * k ^ (d - 1) ≤ f (k ^ d)) {n : ℕ} (hn : k ≤ n) :
    1 / (2 * (k : ℝ) ^ 2 * Real.log k) * n * Real.log n ≤ f n :=
  ErdosSwarm.Erdos588.le_of_pow_bound hk hf hpow hn

/-- Eventual form. -/
example {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℕ} (hf : Monotone f)
    (hpow : ∀ d : ℕ, 1 ≤ d → d * k ^ (d - 1) ≤ f (k ^ d)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (n : ℝ) * Real.log (n : ℝ) ≤ (f n : ℝ) :=
  ErdosSwarm.Erdos588.karteszi_of_pow_bound hk hf hpow

/-- The reduction applied to a concrete monotone function, `f n = n * Nat.log 2 n`, which
satisfies the power bound at `k = 2` (`d * 2 ^ (d - 1) ≤ 2 ^ d * d`). -/
example : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) * Real.log (n : ℝ) ≤ ((n * Nat.log 2 n : ℕ) : ℝ) := by
  refine ErdosSwarm.Erdos588.karteszi_of_pow_bound (k := 2) le_rfl
    (fun a b hab ↦ Nat.mul_le_mul hab (Nat.log_mono_right hab)) fun d _ ↦ ?_
  rw [Nat.log_pow (by norm_num)]
  calc d * 2 ^ (d - 1) ≤ d * 2 ^ d := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ d * d := Nat.mul_comm _ _

/-- Applied to `f_k`: the power bound for every `k ≥ 2` gives the statement of the FC variant
`erdos_588.variants.karteszi`. -/
example (hgrid : ∀ k : ℕ, 2 ≤ k → ∀ d : ℕ, 1 ≤ d →
      d * k ^ (d - 1) ≤ _root_.Erdos588.numLinesWithPointsMax k (k ^ d)) :
    type_of% @_root_.Erdos588.erdos_588.variants.karteszi :=
  ErdosSwarm.Erdos588.karteszi_of_numLinesWithPointsMax_pow hgrid

/- ## 2. The unconditional export: the literal FC statement and the instance `k = 4` -/

/-- The Results theorem has the type of the upstream FC statement. -/
example : type_of% @_root_.Erdos588.erdos_588.variants.karteszi :=
  ErdosSwarm.Results.erdos_588_variants_karteszi

/-- The geometric input is the finite grid bound along the powers of `k` only. -/
example {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    d * k ^ (d - 1) ≤ _root_.Erdos588.numLinesWithPointsMax k (k ^ d) :=
  ErdosSwarm.Erdos588.mul_pow_le_numLinesWithPointsMax hk hd

section Literal

open Erdos588

/-- Pinned FC `588.lean`, lines 120–122, token for token (with `open Erdos588`). -/
example :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (numLinesWithPointsMax k n : ℝ) :=
  ErdosSwarm.Results.erdos_588_variants_karteszi

/-- The instance `k = 4`: `f_4(n) ≫ n log n`. -/
example :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ (numLinesWithPointsMax 4 n : ℝ) :=
  ErdosSwarm.Results.erdos_588_variants_karteszi 4 le_rfl

/-- The instance `k = 4` with its explicit constant `1 / (32 log 4)`, for every `n ≥ 4`. -/
example (n : ℕ) (hn : 4 ≤ n) :
    1 / (32 * Real.log 4) * (n : ℝ) * Real.log (n : ℝ) ≤ (numLinesWithPointsMax 4 n : ℝ) := by
  have h := ErdosSwarm.Erdos588.le_numLinesWithPointsMax_of_le (k := 4) (by norm_num) hn
  norm_num at h ⊢
  exact h

end Literal

#print axioms ErdosSwarm.Erdos588.le_of_pow_bound
#print axioms ErdosSwarm.Erdos588.karteszi_of_pow_bound
#print axioms ErdosSwarm.Erdos588.karteszi_of_numLinesWithPointsMax_pow
#print axioms ErdosSwarm.Erdos588.le_numLinesWithPointsMax_of_le
#print axioms ErdosSwarm.Erdos588.karteszi_lower_bound
#print axioms ErdosSwarm.Results.erdos_588_variants_karteszi
