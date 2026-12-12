import ErdosSwarm

/-!
# Checks for the base-five series of `digitLogExponent 5 {0, 1, 3}` (Erdős #28)

The transitions, the increment `g`, the suffix operator `R` and the terms `u_j` are written out
here and matched with the module's definitions. Then the exact series and the enclosure at every
depth are restated in these explicit terms. Depth `0` gives the coarse interval
`log 12 / (5 log 5) ≤ τ ≤ log 18 / (5 log 5)`, depths `1` and `2` give the first nontrivial
partial sums, and at depth `8` the enclosure of `τ` has width `< 1/1000`.
-/

open ErdosSwarm.Erdos28Windows AdditiveCombinatorics Finset

namespace Erdos28BaseFiveSeriesCheck

/-- The five carry transitions for the high digits `0, …, 4`. -/
def step (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  match r with
  | 0 => (p.1, 2 * p.2)
  | 1 => (2 * p.1 + p.2, p.1)
  | 2 => (p.1 + 2 * p.2, p.2)
  | 3 => (2 * p.1 + p.2, 0)
  | _ => (2 * p.1 + 2 * p.2, 0)

theorem step_eq (r : ℕ) (p : ℕ × ℕ) : step r p = baseFiveStep r p := by
  rcases r with _ | _ | _ | _ | r <;> rfl

/-- The transitions are the carry rules for the ordered counts of `n` and `5^k + n`. -/
example {k n r : ℕ} (hn : n < 5 ^ k) (hr : r < 5) :
    (sumRep (digitBlock 5 {0, 1, 3} (k + 1) : Set ℕ) (n + 5 ^ k * r),
      sumRep (digitBlock 5 {0, 1, 3} (k + 1) : Set ℕ) (5 ^ (k + 1) + (n + 5 ^ k * r))) =
    step r (sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) n,
      sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) (5 ^ k + n)) := by
  rw [step_eq]
  exact baseFivePair_succ hn hr

/-- `g(a, b) = log (2(2 + v)(3 + 4v)) / 5` with `θ = a/(a+b)` and `v = θ(1 - θ)`. -/
noncomputable def g (p : ℕ × ℕ) : ℝ :=
  Real.log (2 * (2 + (p.1 : ℝ) / (p.1 + p.2) * (1 - (p.1 : ℝ) / (p.1 + p.2))) *
    (3 + 4 * ((p.1 : ℝ) / (p.1 + p.2) * (1 - (p.1 : ℝ) / (p.1 + p.2))))) / 5

/-- `Rf(p) = (1/5) ∑_{r<3} f(step r p)`: only the three digits that keep the overflow. -/
noncomputable def R (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (f (step 0 p) + f (step 1 p) + f (step 2 p)) / 5

/-- `u_j = (R^[j] g)(1, 0)`. -/
noncomputable def u (j : ℕ) : ℝ := ((R^[j]) g) (1, 0)

/-- The partial sum `S_m = (2/5) ∑_{j<m} u_j`. -/
noncomputable def S (m : ℕ) : ℝ := (2 / 5) * ∑ j ∈ range m, u j

theorem g_eq : g = baseFiveLogGain := rfl

theorem R_eq : R = baseFiveSuffixOp := by
  funext f p
  simp [R, baseFiveSuffixOp, sum_range_succ, step_eq]

theorem u_eq (j : ℕ) : u j = baseFiveSuffixTerm baseFiveLogGain j := by
  rw [u, R_eq, g_eq]
  rfl

/-- The exact series `τ · log 5 = (2/5) ∑' j, u_j`. -/
theorem series : digitLogExponent 5 {0, 1, 3} * Real.log 5 = (2 / 5) * ∑' j, u j := by
  simp only [u_eq]
  exact digitLogExponent_baseFive_mul_log_eq

/-- The enclosure at every depth `m`. -/
theorem bounds (m : ℕ) :
    S m + (3 / 5 : ℝ) ^ m * (Real.log 12 / 5) ≤ digitLogExponent 5 {0, 1, 3} * Real.log 5 ∧
      digitLogExponent 5 {0, 1, 3} * Real.log 5 ≤ S m + (3 / 5 : ℝ) ^ m * (Real.log 18 / 5) := by
  simp only [S, u_eq]
  exact digitLogExponent_baseFive_mul_log_mem m

private theorem log_five_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)

/-- The same enclosure for `τ` itself, after division by `log 5`. -/
theorem bounds_div (m : ℕ) :
    (S m + (3 / 5 : ℝ) ^ m * (Real.log 12 / 5)) / Real.log 5 ≤ digitLogExponent 5 {0, 1, 3} ∧
      digitLogExponent 5 {0, 1, 3} ≤ (S m + (3 / 5 : ℝ) ^ m * (Real.log 18 / 5)) / Real.log 5 := by
  obtain ⟨h1, h2⟩ := bounds m
  exact ⟨(div_le_iff₀ log_five_pos).mpr h1, (le_div_iff₀ log_five_pos).mpr h2⟩

/-- Depth `0`: the coarse interval `log 12 / (5 log 5) ≤ τ ≤ log 18 / (5 log 5)`. -/
theorem depth_zero :
    Real.log 12 / (5 * Real.log 5) ≤ digitLogExponent 5 {0, 1, 3} ∧
      digitLogExponent 5 {0, 1, 3} ≤ Real.log 18 / (5 * Real.log 5) := by
  have h := bounds_div 0
  simp only [S, range_zero, sum_empty, mul_zero, zero_add, pow_zero, one_mul, div_div] at h
  exact h

theorem g_one_zero : g (1, 0) = Real.log 12 / 5 := by
  norm_num [g]

theorem g_two_one : g (2, 1) = Real.log (1400 / 81) / 5 := by
  norm_num [g]

theorem u_zero : u 0 = Real.log 12 / 5 := g_one_zero

/-- `u_1 = (g(1,0) + g(2,1) + g(1,0))/5`: the digits `0` and `2` fix `(1,0)`, and `1` gives `(2,1)`. -/
theorem u_one : u 1 = (2 * Real.log 12 + Real.log (1400 / 81)) / 25 := by
  have h : u 1 = (g (1, 0) + g (2, 1) + g (1, 0)) / 5 := by
    simp [u, R, step]
  rw [h, g_one_zero, g_two_one]
  ring

/-- Depth `1`: `S_1 = (2/25) log 12`, so `log 12 / 5 ≤ τ log 5 ≤ (2 log 12 + 3 log 18) / 25`. -/
theorem depth_one :
    Real.log 12 / 5 ≤ digitLogExponent 5 {0, 1, 3} * Real.log 5 ∧
      digitLogExponent 5 {0, 1, 3} * Real.log 5 ≤ (2 * Real.log 12 + 3 * Real.log 18) / 25 := by
  obtain ⟨h1, h2⟩ := bounds 1
  have hS : S 1 = 2 / 25 * Real.log 12 := by
    simp only [S, range_one, sum_singleton, u_zero]
    ring
  rw [hS] at h1 h2
  constructor <;> linarith

/-- Depth `2`: `S_2 = (2/5)(u_0 + u_1)`, the first partial sum that also moves the lower end. -/
theorem depth_two :
    (2 / 5) * (Real.log 12 / 5 + (2 * Real.log 12 + Real.log (1400 / 81)) / 25) +
        (9 / 25) * (Real.log 12 / 5) ≤ digitLogExponent 5 {0, 1, 3} * Real.log 5 ∧
      digitLogExponent 5 {0, 1, 3} * Real.log 5 ≤
        (2 / 5) * (Real.log 12 / 5 + (2 * Real.log 12 + Real.log (1400 / 81)) / 25) +
          (9 / 25) * (Real.log 18 / 5) := by
  have h := bounds 2
  simp only [S, sum_range_succ, range_zero, sum_empty, zero_add, u_zero, u_one] at h
  norm_num at h ⊢
  exact h

/-- At depth `2` the lower end beats the coarse one: `1400/81 > 12`. -/
example : Real.log 12 / 5 <
    (2 / 5) * (Real.log 12 / 5 + (2 * Real.log 12 + Real.log (1400 / 81)) / 25) +
      (9 / 25) * (Real.log 12 / 5) := by
  have : Real.log 12 < Real.log (1400 / 81) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- `(3/2)^7 < 25`, so `7 log (3/2) < 2 log 5`. -/
theorem seven_log_lt : 7 * Real.log (3 / 2) < 2 * Real.log 5 := by
  have h1 : Real.log ((3 / 2 : ℝ) ^ 7) = 7 * Real.log (3 / 2) := by
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log ((5 : ℝ) ^ 2) = 2 * Real.log 5 := by
    rw [Real.log_pow]
    norm_num
  rw [← h1, ← h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Depth eight.** After division by `log 5` the enclosure has width `< 1/1000`, from
`(3/2)^7 < 25` and `(3/5)^8 · 2/35 < 1/1000`. -/
theorem depth_eight_width :
    (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 18 / 5)) / Real.log 5 -
      (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 12 / 5)) / Real.log 5 < 1 / 1000 := by
  have hlog : Real.log 18 - Real.log 12 = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h7 := seven_log_lt
  have h5 := log_five_pos
  rw [← sub_div, div_lt_iff₀ h5]
  have : S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 18 / 5) - (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 12 / 5)) =
      (3 / 5 : ℝ) ^ 8 / 5 * Real.log (3 / 2) := by
    rw [← hlog]
    ring
  rw [this]
  norm_num
  nlinarith

/-- The depth-eight enclosure of `τ` itself. -/
theorem depth_eight :
    (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 12 / 5)) / Real.log 5 ≤ digitLogExponent 5 {0, 1, 3} ∧
      digitLogExponent 5 {0, 1, 3} ≤ (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 18 / 5)) / Real.log 5 ∧
      (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 18 / 5)) / Real.log 5 -
        (S 8 + (3 / 5 : ℝ) ^ 8 * (Real.log 12 / 5)) / Real.log 5 < 1 / 1000 :=
  ⟨(bounds_div 8).1, (bounds_div 8).2, depth_eight_width⟩

/--
info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_baseFive_mul_log_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms digitLogExponent_baseFive_mul_log_eq

/--
info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_baseFive_mul_log_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms digitLogExponent_baseFive_mul_log_mem

/--
info: 'Erdos28BaseFiveSeriesCheck.series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms series

/--
info: 'Erdos28BaseFiveSeriesCheck.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bounds

/--
info: 'Erdos28BaseFiveSeriesCheck.depth_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms depth_eight

end Erdos28BaseFiveSeriesCheck
