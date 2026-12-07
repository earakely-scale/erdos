import ErdosSwarm

/-!
# From the finite grid-direction bound to Solymosi–Stojaković (Erdős problem 588)

Step 3 of #588 thread entry 19535. `ErdosSwarm.Erdos588.near_quadratic_of_grid_bound` turns the
finite bound `m^(2d) ≤ (1 + d (m-1)^2) f(k (k m)^d)` (for all `m, d ≥ 1`) of any monotone
`f : ℕ → ℕ` into `c · n^(2 - C/√(log n)) ≤ f n` for large `n`, with no further assumption on `f`.
With the accepted monotonicity of `f_k` this gives the Formal Conjectures `solymosi_stojakovic`
statement from the finite bound of step 2 (t-25b4845e65).
-/

open Filter

/-- The generic reduction, with no asymptotic assumption on `f`. -/
example {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ℕ} (hf : Monotone f)
    (hb : ∀ m d : ℕ, 1 ≤ m → 1 ≤ d →
      m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) * f (k * (k * m) ^ d)) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤ (f n : ℝ) :=
  ErdosSwarm.Erdos588.near_quadratic_of_grid_bound hk hf hb

/-- The FC statement taken with `type_of%`, from the finite bound for every `k ≥ 4`. -/
example (hb : ∀ k : ℕ, 4 ≤ k → ∀ m d : ℕ, 1 ≤ m → 1 ≤ d →
      m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) * Erdos588.numLinesWithPointsMax k (k * (k * m) ^ d)) :
    type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic :=
  ErdosSwarm.Erdos588.solymosi_stojakovic_of_grid_bound hb

/-- The same statement with explicit binders. -/
example (hb : ∀ k : ℕ, 4 ≤ k → ∀ m d : ℕ, 1 ≤ m → 1 ≤ d →
      m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) * Erdos588.numLinesWithPointsMax k (k * (k * m) ^ d)) :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (Erdos588.numLinesWithPointsMax k n : ℝ) :=
  ErdosSwarm.Erdos588.solymosi_stojakovic_of_grid_bound hb

/-- `k = 4`: only the finite bound for `f_4` is needed. -/
example (hb : ∀ m d : ℕ, 1 ≤ m → 1 ≤ d →
      m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) * Erdos588.numLinesWithPointsMax 4 (4 * (4 * m) ^ d)) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (Erdos588.numLinesWithPointsMax 4 n : ℝ) :=
  ErdosSwarm.Erdos588.near_quadratic_of_grid_bound (by norm_num)
    (ErdosSwarm.Erdos588.monotone_numLinesWithPointsMax 4) hb

/- Unconditional, with the finite bound of step 2 (`pow_two_mul_le_mul_numLinesWithPointsMax`). -/

/-- The exported Results theorem is the FC statement, taken with `type_of% @_root_`. -/
example : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic :=
  ErdosSwarm.Results.erdos_588_variants_solymosi_stojakovic

/-- The same theorem with the FC binders written out. -/
example : ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (Erdos588.numLinesWithPointsMax k n : ℝ) :=
  ErdosSwarm.Results.erdos_588_variants_solymosi_stojakovic

/-- `k = 4`, unconditionally. -/
example : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (Erdos588.numLinesWithPointsMax 4 n : ℝ) :=
  ErdosSwarm.Results.erdos_588_variants_solymosi_stojakovic 4 le_rfl

/-- `k = 4` straight from the generic reduction and the step-2 finite bound. -/
example : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (Erdos588.numLinesWithPointsMax 4 n : ℝ) :=
  ErdosSwarm.Erdos588.near_quadratic_of_grid_bound (by norm_num)
    (ErdosSwarm.Erdos588.monotone_numLinesWithPointsMax 4) fun m d _ _ =>
      ErdosSwarm.Erdos588.pow_two_mul_le_mul_numLinesWithPointsMax (by norm_num) m d

#print axioms ErdosSwarm.Erdos588.near_quadratic_of_grid_bound
#print axioms ErdosSwarm.Erdos588.solymosi_stojakovic_of_grid_bound
#print axioms ErdosSwarm.Results.erdos_588_variants_solymosi_stojakovic
