import ErdosSwarm

/-! Check the finite Solymosi–Stojaković bound from equal-radius grid directions (Erdős #588). -/

open ErdosSwarm.Erdos588

/-- The displayed unconditional finite inequality for `k ≥ 2`, `m ≥ 1`, `d ≥ 1`. -/
example {k m d : ℕ} (hk : 2 ≤ k) (_hm : 1 ≤ m) (_hd : 1 ≤ d) :
    m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) *
      _root_.Erdos588.numLinesWithPointsMax k (k * (k * m) ^ d) :=
  pow_two_mul_le_mul_numLinesWithPointsMax hk m d

/-- Boundary `m = 1`: a single grid point and the zero direction give one rich line. -/
example {k d : ℕ} (hk : 2 ≤ k) :
    1 ≤ _root_.Erdos588.numLinesWithPointsMax k (k * k ^ d) := by
  simpa using pow_two_mul_le_mul_numLinesWithPointsMax hk 1 d

/-- Boundary `k = 2`. -/
example (m d : ℕ) :
    m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) *
      _root_.Erdos588.numLinesWithPointsMax 2 (2 * (2 * m) ^ d) :=
  pow_two_mul_le_mul_numLinesWithPointsMax le_rfl m d

/-- `k = 4`, `m = 3`, `d = 2`: `81 ≤ 9 * f_4(576)`. -/
example : 81 ≤ 9 * _root_.Erdos588.numLinesWithPointsMax 4 576 := by
  simpa using pow_two_mul_le_mul_numLinesWithPointsMax (by norm_num : 2 ≤ 4) 3 2

/-- The radius count used above: some radius class has at least `m^d / (1 + d (m-1)^2)` points. -/
example (m d : ℕ) : ∃ y : ℕ, m ^ d ≤ (1 + d * (m - 1) ^ 2) *
    (Finset.univ.filter fun a : Fin d → Fin m ↦ digitSqSum a = y).card :=
  exists_radius_class m d

#print axioms ErdosSwarm.Erdos588.pow_two_mul_le_mul_numLinesWithPointsMax
