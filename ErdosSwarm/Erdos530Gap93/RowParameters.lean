import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NormNum

/-!
# Parameters for the 93/100 width bound in Erdős #530

These are the constants, five-tent kernel and errors for the row with
`m₀ = 2^166` in `experiments/erdos530/upper-slope2/NOTES.md`, §§2, 5–6.
-/

namespace ErdosSwarm.Erdos530Gap93

noncomputable section

def delta : unitInterval := ⟨29243 / 216000, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)
def eta : ℝ := 298 / 10 ^ 7
def gamma : ℝ := 141 / 10 ^ 6
def kappa : ℝ := q + gamma
def beta : ℝ := 271 / 1000
def rho : ℝ := 1 / 60
def xi : ℝ := 1 / 128
def capC : ℝ := 33 / 32
def capA : ℝ := 19 / 10
def firstLevel : ℕ := 27 * 2 ^ 43
def lastLevel : ℕ := 9 * 2 ^ 26

/-- Final record fraction `f_l` of threshold Lemma 5 (4), evaluated at `l = 17/20`. -/
def finalFrac : ℝ :=
  let l : ℝ := 17 / 20
  let d := capA - l
  let e := 3 * d + l / 2
  let z := 24 * d + 8 * l / 3 + (2 + 2 / (lastLevel : ℝ)) * e
  (d + e / 8 + z / 1024) / lastLevel

/-- The five broad tents `(k, w)` of the kernel. -/
def tents : List (ℕ × ℕ) := [(42, 54), (108, 99), (132, 89), (156, 332), (192, 163)]

/-- Broad part of `K_r`: `∑ w (k - |r|)₊ / (1024 k²)`. -/
def broad (r : ℕ) : ℝ := (tents.map fun kw => (kw.2 * (kw.1 - r) : ℕ) / (1024 * (kw.1 : ℝ) ^ 2)).sum

/-- The integer-displacement kernel `K_r = (287/1024)·[r = 0] + broad r`. -/
def K (r : ℕ) : ℝ := (if r = 0 then 287 / 1024 else 0) + broad r

/-- `W(r/240) = 240 K_r`, interpolated linearly. -/
def W (z : ℝ) : ℝ :=
  let r := |240 * z|
  240 * ((1 - Int.fract r) * K ⌊r⌋₊ + Int.fract r * K (⌊r⌋₊ + 1))

/-- The error terms (7) at `m₀ = 2^166` and the certified radius range. -/
def capJ : ℝ := 32 * (lastLevel : ℝ) ^ 2 + 8 * lastLevel
def errU0 : ℝ := (1024 * capC ^ 2 * capJ / (6 * lastLevel) + 24 * capC * (lastLevel : ℝ) ^ 2) /
  Real.sqrt (2 ^ 166)
def errU1 : ℝ := 2 * capC * lastLevel * (1 + 300 * capJ) / 2 ^ 166
def errU2 : ℝ := 96 * 17 * Real.sqrt (lastLevel / 2 ^ 166) +
  (208 * 1024 * capA * (lastLevel : ℝ) ^ 3 + capC) / 2 ^ 166
def maxRadius : ℝ := 2 * (delta : ℝ) / eta + rho

end

end ErdosSwarm.Erdos530Gap93
