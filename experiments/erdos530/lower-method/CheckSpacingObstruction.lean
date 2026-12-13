import ErdosSwarm

/-!
# Check: Erdős #530, the common-spacing obstruction (formulas (3)–(4))

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos530/lower-method/CheckSpacingObstruction.lean`

"The full-row spacing attempt" in `experiments/erdos530/lower-method/NOTES.md`.
-/

open ErdosSwarm.Erdos530SpacingObstruction

-- 1. The test table `u(h)` and the certificate `B(h, ρ, τ)` of (3), written out.
example (h : ℝ) : spacingTestBound h =
    if h ≤ 1 then (4 * h ^ 2 - 8 * h + 5) / (8 * h ^ 2)
    else if h ≤ 3 / 2 then (4 * h ^ 2 - 12 * h + 11) / (24 * h ^ 2)
    else 1 / (8 * h ^ 3) := rfl

example (h ρ τ : ℝ) : spacingCertificate h ρ τ =
    (ρ / 2 - ρ ^ 2 / 8 + τ / 3 * max (h ^ 2 * ρ ^ 2 - h * ρ) 0) / Real.sqrt ρ := rfl

-- 2. `u(h) ≤ p² = 1/(2h)²`, hence `D₀ ≥ 1/24`.
example {h : ℝ} (hh : 1 / 2 ≤ h) : spacingTestBound h ≤ 1 / (2 * h) ^ 2 :=
  spacingTestBound_le_sq hh

example {h : ℝ} (hh : 1 / 2 ≤ h) : 1 / 24 ≤ 1 / 8 - h ^ 2 * spacingTestBound h / 3 :=
  one_div_twentyFour_le hh

-- 3. Formula (4) on all three intervals.
example {h : ℝ} (hh : 1 / 2 ≤ h) :
    1152 * (1 / 2 - h * spacingTestBound h / 3) ^ 3 ≤
      1331 * (1 / 8 - h ^ 2 * spacingTestBound h / 3) :=
  certificate_four hh

-- 4. The obstruction: no centre `h ≥ 1/2`, load `ρ > 0` and `τ ≤ u(h)` beats `C_row`.
example {h ρ τ : ℝ} (hh : 1 / 2 ≤ h) (hρ : 0 < ρ) (hτ : τ ≤ spacingTestBound h) :
    spacingCertificate h ρ τ ≤ Real.sqrt (1331 / 7776) :=
  spacingCertificate_le hh hρ hτ

-- 5. Sharpness at `h = 1`, `ρ = 11/6`, `τ = u(1) = 1/8`.
example : spacingTestBound 1 = 1 / 8 := spacingTestBound_one

example : spacingCertificate 1 (11 / 6) (1 / 8) = Real.sqrt (1331 / 7776) :=
  spacingCertificate_one

-- The table values at the interval ends: `u(1/2) = 1 = p²`, `u(3/2) = 1/27 = p³`.
example : spacingTestBound (1 / 2) = 1 := by unfold spacingTestBound; norm_num
example : spacingTestBound (3 / 2) = 1 / 27 := by unfold spacingTestBound; norm_num

-- The two branches of the table agree at `h = 3/2` (`T₃` at `p = 1/3` is `p³`).
example : (4 * (3 / 2 : ℝ) ^ 2 - 12 * (3 / 2) + 11) / (24 * (3 / 2) ^ 2) = 1 / (8 * (3 / 2) ^ 3) := by
  norm_num

-- `C_row² = 1331/7776` exceeds `c₀² = 4/27`: the zero-surplus branch is below `C_row`.
example : (4 / 27 : ℝ) < 1331 / 7776 := by norm_num

/-- info: 'ErdosSwarm.Erdos530SpacingObstruction.certificate_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certificate_four

/-- info: 'ErdosSwarm.Erdos530SpacingObstruction.spacingCertificate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spacingCertificate_le

/--
info: 'ErdosSwarm.Erdos530SpacingObstruction.spacingCertificate_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms spacingCertificate_one
