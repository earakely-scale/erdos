import ErdosSwarm

/-!
Fixture for Erdős #270, `erdos_270` (some `f → ∞` makes the series rational).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Filter

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos270.erdos_270 :=
  ErdosSwarm.Results.erdos_270

namespace Erdos270

/-- FC's statement, restated literally (FC opens `Filter` inside `namespace Erdos270`). -/
example : ¬ ∀ f : ℕ → ℕ, Tendsto f atTop atTop → Irrational (series f) :=
  ErdosSwarm.Results.erdos_270

end Erdos270

/-- The witness unfolded: `f → ∞` and FC's series, written out, sums to `31/10`. -/
example : Tendsto ErdosSwarm.Erdos270Rational.f atTop atTop ∧
    HasSum (fun n : ℕ =>
      (∏ i ∈ Finset.Icc (n + 2) (n + 1 + ErdosSwarm.Erdos270Rational.f (n + 1)), (i : ℝ))⁻¹)
      (31 / 10) :=
  ⟨ErdosSwarm.Erdos270Rational.f_tendsto, ErdosSwarm.Erdos270Rational.hasSum_f⟩

/-- So the series is the rational `31/10`. -/
example : Erdos270.series ErdosSwarm.Erdos270Rational.f = 31 / 10 :=
  ErdosSwarm.Erdos270Rational.hasSum_f.tsum_eq

/-- The one-step tail identity behind the invariant: `V K n = t n (K+1) + V K (n+1)`. -/
example (K n : ℕ) (hK : 1 ≤ K) :
    ErdosSwarm.Erdos270Rational.V K n =
      ErdosSwarm.Erdos270Rational.t n (K + 1) + ErdosSwarm.Erdos270Rational.V K (n + 1) :=
  ErdosSwarm.Erdos270Rational.V_step hK n

/-- info: 'ErdosSwarm.Results.erdos_270' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_270

/-- info: 'ErdosSwarm.Erdos270Rational.rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos270Rational.rational
