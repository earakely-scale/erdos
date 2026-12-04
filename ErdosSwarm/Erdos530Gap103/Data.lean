import ErdosSwarm.Erdos530Gap.Data

/-!
# Shared definitions for the 102/103 upper bound in Erdős #530

Definitions of `experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`, used by the
proved lemmas of `ErdosSwarm/Erdos530Gap103/`. They were stated in `Plan.lean` and move
here as the lemmas that need them land; the remaining ones are still in `Plan.lean`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset

noncomputable section

/-- The covering deficit `τ = 1/R`, `R = 32`. -/
def tau : ℝ := 1 / 32

/-- The margin `g` of §5, row `R = 32`, `N ≥ 2^720`. -/
def gap : ℝ := 13 / 10 ^ 6

/-- The tail parameter `z₀` of §5. -/
def tail : ℝ := 12 / 10 ^ 6

/-- The reserve in the entropy estimate of §5. -/
def reserve : ℝ := 1 / 10 ^ 14

/-- The logarithmic bound on the number of recorded sets in one initial container
of size at most `5 m`, from §1. -/
def recordLog (m : ℝ) : ℝ :=
  160 * m ^ (7 / 8 : ℝ) * (1 + Real.log m / 8 - Real.log 32)

/-- The kernel `W` of §4 (`q = 24`, `H = 7`, `β = 8/25`): a tent of width `7` and area
`17/25` plus a tent of width `1/24` and area `8/25`. Even, nonnegative, decreasing on the
positive axis, supported in `[-7, 7]`, of integral one. -/
def kernel (y : ℝ) : ℝ :=
  17 / 25 / 7 * max 0 (1 - |y| / 7) + 8 / 25 * 24 * max 0 (1 - 24 * |y|)

/-- The coordinate `u_z = R (z − 1/2)/M`. -/
def coord (M : ℕ) (z : ℤ) : ℝ := 32 * ((z : ℝ) - 1 / 2) / M

/-- `Q` of §3: the kernel weight of the positive integers that are not differences of `S`. -/
def missingWeight (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
    kernel (32 * (d : ℝ) / M)

end

end ErdosSwarm.Erdos530Gap103
