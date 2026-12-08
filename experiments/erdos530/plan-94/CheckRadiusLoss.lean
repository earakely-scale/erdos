import ErdosSwarm

/-! # Equality cases for the Erdős #530 radius-rounding bound -/

open ErdosSwarm.Erdos530Gap94

example {b R ε : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hclose : |R - 1 / b| ≤ ε) :
    (R * b - 1) ^ 2 / (R * b) ≤ ε ^ 2 * b :=
  radius_rounding_loss_le hb hR hclose

-- The midpoint between grid radii 1 and 81/80 attains the bound at R = 1.
example : (1 * (160 / 161 : ℝ) - 1) ^ 2 / (1 * (160 / 161)) =
    (1 / 160) ^ 2 * (160 / 161) := by
  apply le_antisymm
  · exact radius_rounding_loss_le (by norm_num) (by norm_num) (by norm_num)
  · norm_num

-- A radius equal to 1/b incurs zero loss.
example : (2 * (1 / 2 : ℝ) - 1) ^ 2 / (2 * (1 / 2)) = 0 := by
  apply le_antisymm
  · calc
      _ ≤ (0 : ℝ) ^ 2 * (1 / 2) :=
        radius_rounding_loss_le (by norm_num) (by norm_num) (by norm_num)
      _ = 0 := by norm_num
  · norm_num

#print axioms radius_rounding_loss_le
