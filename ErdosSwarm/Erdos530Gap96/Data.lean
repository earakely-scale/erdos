import ErdosSwarm.Erdos530Gap.Data

/-!
# Shared definitions for the 24/25 upper bound in Erdős #530

The outer cover uses the `2/25` row of `experiments/erdos530/upper-large-deficit/NOTES.md`.
The two-tent kernel comes from `experiments/erdos530/upper-deletion-sharper/NOTES.md` §§3–4.
`PLAN.md` specifies the fixed refinement level and deletion probability used here.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

set_option exponentiation.threshold 1024

/- ## Constants (`upper-deletion-sharper/NOTES.md` §5) -/

/-- The outer deficit `σ = 2/25`: Sidon sets of size at least `(23/25)m` are covered. -/
def sigma : ℝ := 2 / 25

/-- The container width coefficient `A = 401` of the `2/25` row (`|C| ≤ 401m`; the row gives
`(1 + 4800σ)m = 385m`). -/
def width : ℝ := 401

/-- The fixed refinement level `L = 2^46`. -/
def level96 : ℕ := 2 ^ 46

/-- The record fraction `f = ρA` with `ρ = 18/2^46`: a leaf records at most `f·m` vertices. -/
def recFrac : ℝ := 18 / 2 ^ 46 * width

/-- The normalized log count of the leaves of one container, `ρA(1 − log ρ)`. -/
def refineRate : ℝ := 18 / 2 ^ 46 * width * (1 - Real.log (18 / 2 ^ 46))

/-- The deletion probability `δ = 163/2000`; `1 − δ − η > (23/24)²`. -/
def delta : unitInterval := ⟨163 / 2000, by constructor <;> norm_num⟩

/-- The host slack `η = 10⁻⁹` for the Hoeffding tail of the host size. -/
def eta : ℝ := 1 / 10 ^ 9

/-- The tilt of the tail bound `IndepTail`. -/
def tilt : ℝ := 101 / 100

/-- The host `M = ⌊N/(1 − δ − η)⌋`. -/
def host96 (N : ℕ) : ℕ := ⌊(N : ℝ) / (1 - (delta : ℝ) - eta)⌋₊

/-- `Q₄ = AmL³`, the bound on edge-free additive quadruples of a terminal graph (§2). -/
def quadBound (m : ℝ) : ℝ := width * m * (level96 : ℝ) ^ 3

/-- `V = 4AmL³` of (3). -/
def repBound (m : ℝ) : ℝ := 4 * width * m * (level96 : ℝ) ^ 3

/-- `J = 64 √m L^(3/2)` of (4). -/
def multBound (m : ℝ) : ℝ := 64 * Real.sqrt m * (level96 : ℝ) ^ (3 / 2 : ℝ)

/-- `P = 2^16 m^(3/2) L^(1/2)`, the bound on ordered solutions of `v + w = 2a` in `U` (§2). -/
def progBound (m : ℝ) : ℝ := 2 ^ 16 * m ^ (3 / 2 : ℝ) * (level96 : ℝ) ^ (1 / 2 : ℝ)

/-- The packing scale `H = 2^434 (m/2^512)^(7/8)` (§5). -/
def packScale (m : ℝ) : ℝ := 2 ^ 434 * (m / 2 ^ 512) ^ (7 / 8 : ℝ)

/- ## Counting functions -/

/-- `r_S(d)`: the representations `a − b = d` with `a, b ∈ S`. -/
def diffCount (S : Finset ℕ) (d : ℕ) : ℕ := ((S ×ˢ S).filter fun p => p.1 = p.2 + d).card

/-- The ordered representations `a + b = j` with `a, b ∈ S`. -/
def sumCount (S : Finset ℕ) (j : ℕ) : ℕ := ((S ×ˢ S).filter fun p => p.1 + p.2 = j).card

/-- The ordered solutions of `v + w = 2a` in `U`. -/
def progCount (U : Finset ℕ) : ℕ :=
  ((U ×ˢ U ×ˢ U).filter fun t => t.1 + t.2.1 = 2 * t.2.2).card

/- ## Kernel of Lemma 4 -/

/-- The tent `T_h(z) = (1 − |z|/h)₊/h` of integral one. -/
def tent (h z : ℝ) : ℝ := max 0 (1 - |z| / h) / h

/-- `W = T_{1/12}/4 + 3T_6/4`, with `W(0) = 25/8`. -/
def W96 (z : ℝ) : ℝ := tent (1 / 12) z / 4 + 3 * tent 6 z / 4

/- ## Outer cover -/

/-- The fingerprints of the `2/25` row: containers of size at most `401m`. -/
def fingerprints96 (M : ℕ) : Finset (Finset ℕ) :=
  (host M).powerset.filter fun T =>
    (T.card : ℝ) ≤ 2 * fingerprintRate M sigma * Real.sqrt M ∧
    ((extension M T).card : ℝ) ≤ width * Real.sqrt M

/-- The cover of the `2/25` row. -/
def Cover96 : Prop :=
  ∀ {M : ℕ}, (2 : ℝ) ^ 512 ≤ Real.sqrt M →
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M sigma) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ width * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M sigma ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C

/- ## Deletion tail -/

/-- The pair tail of the plan: the tilted bound of `IndepTail` for one leaf, times the
number of containers and leaves, is below `1/4`. -/
def PairTail96 : Prop :=
  ∀ {M : ℕ} (_hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {α n : ℕ}
    (_hα0 : (seedSize M sigma : ℝ) - recFrac * Real.sqrt M ≤ α)
    (_hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (_hsize : ∀ lam : ℝ, 1 / 1000 ≤ lam → lam ≤ sigma →
      (1 - lam - recFrac) * Real.sqrt M ≤ α → (n : ℝ) < α + 25 / 2 * lam * Real.sqrt M),
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (coverLog M sigma + refineRate * Real.sqrt M) *
      (tilt ^ (-((seedSize M sigma : ℝ) - recFrac * Real.sqrt M)) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4

end

end ErdosSwarm.Erdos530Gap96
