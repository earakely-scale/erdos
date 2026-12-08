import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Loss from rounding the radius in Erdős #530

Equation (10) of `experiments/erdos530/upper-slope/NOTES.md`, §4, bounds the
loss when a certified radius `R` lies within `ε` of the ideal radius `1 / b`.
-/

namespace ErdosSwarm.Erdos530Gap94

/-- The loss is at most the squared radius error times the mass `b`. -/
theorem radius_rounding_loss_le {b R ε : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hclose : |R - 1 / b| ≤ ε) :
    (R * b - 1) ^ 2 / (R * b) ≤ ε ^ 2 * b := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsquare : (R - 1 / b) ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (hclose.trans (le_abs_self ε))
  calc
    (R * b - 1) ^ 2 / (R * b) = (R - 1 / b) ^ 2 * (b / R) := by
      field_simp [hb.ne', hRpos.ne']
    _ ≤ ε ^ 2 * b := mul_le_mul hsquare (div_le_self hb.le hR)
      (div_nonneg hb.le hRpos.le) (sq_nonneg ε)

end ErdosSwarm.Erdos530Gap94
