import ErdosSwarm.Erdos530Gap.Data
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The five windows for the covering with coefficient 96

The entries are the widths, coefficients and ramp factors in the appendix of
`experiments/erdos530/paper/gap.tex`. The positive and negative displacements
have different weights. All entries below are exact rationals in `ℝ`.
-/

namespace ErdosSwarm.Erdos530Gap.Row

open Finset

noncomputable section

def windows : List (ℝ × ℝ × ℝ) :=
  [(50, 48 / 10, 965 / 1000), (20, 106 / 10, 94 / 100),
   (925 / 100, 215 / 10, 915 / 1000), (54 / 10, 245 / 10, 905 / 1000),
   (225 / 100, 45, 89 / 100)]

def beta : ℝ := 31 / 500

def weight (u : ℝ) : ℝ :=
  (windows.map fun (l, c, _) => c * max (1 - u / l) 0).sum

def envelope (w : ℝ) : ℝ := ⨅ j : ℕ, (j : ℝ) + w / (j + 1)

def forward (u : ℝ) : ℝ := envelope (weight u)

def backward (u : ℝ) : ℝ := envelope (beta * weight u)

def peak : ℝ := 491 / 25

def ramp (u : ℝ) : ℝ :=
  (windows.map fun (l, c, a) => (1 + beta) * c * a / (2 * l) * (max (l - u) 0) ^ 2).sum

def position (M a : ℕ) : ℝ := ((a : ℝ) - 1 / 2) / M

def localKernel (τ z y : ℝ) : ℝ :=
  if z < y then forward ((y - z) / τ)
  else if y < z then backward ((z - y) / τ) else 0

def score (M : ℕ) (τ : ℝ) (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ a ∈ S, localKernel τ (position M x) (position M a)

/-- Both signs share the same missing positive differences. For this row
the weights vanish beyond `τ * M * 50 ≤ M`. -/
def missing (M : ℕ) (τ : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => differenceStarts S d = ∅),
    (1 + beta) * weight (d / (τ * M))

def integralKernel (τ z : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..1, localKernel τ z y) / τ

def varianceBound (τ κ z : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..1, (localKernel τ z y -
    κ * (ramp (y / τ) + ramp ((1 - y) / τ)) / 48) ^ 2) / τ

/-- The full error `E₀` from smoothing with ε = 10⁻⁵ and from the diagonal. -/
def smoothingError : ℝ :=
  (4 * peak + 2 * ramp 0 / 48) * (2 * (1 / 100000 : ℝ) ^ 2 + 3 / 100000) +
    (70623 / 625) / (96 * 10 ^ (14 : ℕ))

/-- The right side of the appendix's inequality (certificate), before testing its sign. -/
def lowerScore (τ κ z : ℝ) : ℝ :=
  κ * integralKernel τ z -
    (18785187 / 20000 + 54166941056067 / 16000000000) / 48 -
    smoothingError - Real.sqrt ((2001 / 1000) * varianceBound τ κ z)

end

end ErdosSwarm.Erdos530Gap.Row
