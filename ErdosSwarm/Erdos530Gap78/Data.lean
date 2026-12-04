import ErdosSwarm.Erdos530Gap103.Data

/-!
# Shared definitions for the 77/78 upper bound in Erdős #530

The cover constants, kernel and endpoint score are from §1 of
`experiments/erdos530/upper-smaller-k2/NOTES.md`. The refined-pair count and
deletion parameters are used in §3.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

noncomputable section

/-- The deficit `τ = 1/32` (shared with the 102/103 row). -/
abbrev tau : ℝ := Erdos530Gap103.tau

/-- The covering coefficient of Theorem 1 of the note. -/
def K : ℝ := 7

/-- The exceptional coefficient `s = 7999/1000` of §1. -/
def sCoef : ℝ := 7999 / 1000

/-- The allowance `ε = 1/1250` of §1 (as in the 102/103 row). -/
def eps : ℝ := 1 / 1250

/-- The log count (6) of the refined pairs in one container. -/
def refinedLog (m : ℝ) : ℝ := 24 * m ^ (27 / 32 : ℝ) * (1 + 5 / 16 * Real.log m)

/-- `δ = 0.036925` (table of §3, row `R = 32`, `N ≥ 2^720`). -/
def delta : unitInterval := ⟨36925 / 10 ^ 6, by constructor <;> norm_num⟩

/-- The tilt `y = 1.0003` of the exponential moment. -/
def tilt : ℝ := 10003 / 10000

/-- The kernel `W` of §1 (`q = 24`, `H = 5`, `β = 3/10`): a tent of width `5` and area
`7/10` plus a tent of width `1/24` and area `3/10`. -/
def kernel (y : ℝ) : ℝ :=
  7 / 10 / 5 * max 0 (1 - |y| / 5) + 3 / 10 * 24 * max 0 (1 - 24 * |y|)

/-- Heights (in thousandths) of the left endpoint profile at `j/2`, `j = 0, …, 8`. -/
def profileHeights : List ℝ := [1000, 650, 463, 330, 228, 146, 77, 16, 0]

/-- The left endpoint profile: linear interpolation of `profileHeights`, zero from `4` on
and left of `0`. -/
def profile (y : ℝ) : ℝ :=
  if y < 0 ∨ 4 ≤ y then 0
  else
    (profileHeights.getD ⌊2 * y⌋₊ 0 * (1 - (2 * y - ⌊2 * y⌋₊)) +
      profileHeights.getD (⌊2 * y⌋₊ + 1) 0 * (2 * y - ⌊2 * y⌋₊)) / 1000

/-- `ψ` on `[0, 32]`: the profile and its reflection; zero outside. -/
def psi (y : ℝ) : ℝ := if 0 ≤ y ∧ y ≤ 32 then profile y + profile (32 - y) else 0

/-- The score (1) of an incidence of the outsider at `t` with the seed point at `y`, whose
transported seed point is `gy`: complementary endpoint weights when `gy` is in the host,
the full kernel weight otherwise. -/
def score (t y gy : ℝ) : ℝ :=
  if 0 ≤ gy ∧ gy ≤ 32 then kernel (y - t) / 2 * (1 + psi t - psi gy) else kernel (y - t)

/-- `Q` of §1 for the new kernel: the weight of the positive integers that are not
differences of `S`. -/
def missingWeight (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
    kernel (32 * (d : ℝ) / M)

/-- The refinement level `L = ⌈m^(5/32)⌉` of Theorem 5. -/
def level532 (m : ℝ) : ℕ := ⌈m ^ (5 / 32 : ℝ)⌉₊

end

end ErdosSwarm.Erdos530Gap78
