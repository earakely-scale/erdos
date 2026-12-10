import ErdosSwarm

/-! Root-import checks for the finite width W6 and the radius lemmas W4–W5. -/

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (leaves)

-- The Plan.lean statement, unchanged.
example (_hc : Census) (_ha : AlphaUpper) (_hu : PackedUpper)
    (_hl : ScaledLower) (_he : type_of% @error_row) : FiniteWidth :=
  width_of_bounds _hc _ha _hu _hl _he

-- The moved definitions keep the Plan.lean text.
example : PackedUpper ↔
    ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
      ∀ P ∈ leaves C (lastLevel M), ∀ S ⊆ P.live, P.graph.IsIndepSet (S : Set ℕ) →
      (S.card : ℝ) ≤ 2 * m M → ∀ B ⊆ P.live \ S, ∀ R ∈ Set.Icc 1 maxRadius,
      (B.card : ℝ) ≤ 2 * m M / R →
        ∃ g : ℕ → Bool × ℤ, totalScore M R S B g ≤ R + incidenceError (w M) R :=
  Iff.rfl

example : FiniteWidth ↔
    ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
      ∀ P ∈ leaves C (lastLevel M), (kappa - recFrac M) * m M ≤ alpha P →
        (alpha P : ℝ) + (delta : ℝ) * ((P.live.card : ℝ) - alpha P) < (1 + eta) * m M :=
  Iff.rfl

-- The width conclusion written out at one retained leaf.
example (hc : Census) (ha : AlphaUpper) (hu : PackedUpper) (hl : ScaledLower)
    {M : ℕ} (hm : LargeHost M) {C : Finset ℕ} (hC : C ⊆ host M) (hcard : (C.card : ℝ) ≤ 4 * m M)
    (P : ErdosSwarm.Erdos530Gap.Leaf) (hP : P ∈ leaves C (lastLevel M))
    (hret : (kappa - recFrac M) * m M ≤ alpha P) :
    (alpha P : ℝ) + (delta : ℝ) * ((P.live.card : ℝ) - alpha P) < (1 + eta) * m M :=
  width_of_bounds hc ha hu hl @error_row hm hC hcard P hP hret

-- W4 at the endpoint b = 1 and W5 at the largest radius.
example : ∃ n : ℕ, 320 ≤ n ∧ 4 ∣ n ∧ |(n : ℝ) / 320 - 1 / 1| ≤ rho :=
  nearest_radius one_pos le_rfl

example {M : ℕ} (hm : LargeHost M) :
    incidenceError (w M) maxRadius < 2 * eta * (1 - rho) * maxRadius :=
  error_row hm ⟨by norm_num [maxRadius, delta, eta, rho], le_rfl⟩

-- The excess identity at R = 2, x = 1 and b = η/δ, where δb = 1 - x + η.
example : 2 * (2 * (eta / delta)) * 2 * 1 - (2 * (eta / delta)) ^ 2 * (2 - beta) - 2 -
      2 * eta * (2 * (eta / delta)) * 2 =
    2 * (rho ^ 2 * (eta / delta) * (2 * (eta / delta)) - (2 * (eta / delta) - 1) ^ 2) :=
  width_excess 2 (eta / delta) 1 (by norm_num [eta, delta])

#print axioms ErdosSwarm.Erdos530Gap94.width_of_bounds
#print axioms ErdosSwarm.Erdos530Gap94.nearest_radius
#print axioms ErdosSwarm.Erdos530Gap94.error_row
