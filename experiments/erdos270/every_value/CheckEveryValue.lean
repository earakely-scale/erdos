import ErdosSwarm

/-!
Fixture for Erdős #270, `variants.every_value` (every `α > 0` is the sum for some `f → ∞`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Filter

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos270.erdos_270.variants.every_value :=
  ErdosSwarm.Results.erdos_270_variants_every_value

namespace Erdos270

/-- FC's statement, restated literally (FC opens `Filter` inside `namespace Erdos270`). -/
example (α : ℝ) (hα : 0 < α) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      HasSum (fun n : ℕ => (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) α :=
  ErdosSwarm.Results.erdos_270_variants_every_value α hα

end Erdos270

open ErdosSwarm.Erdos270Rational ErdosSwarm.Erdos270EveryValue in
/-- The prefix lands strictly within `1/(N+2)` below `α`, and from any `Inv n₀ (1, r₀)` state the
greedy tail sums to `r₀`. -/
example (α : ℝ) (hα : 0 < α) :
    (∃ L N : ℕ, 3 ≤ N ∧ α - 1 / ((N : ℝ) + 2) < Q L N ∧ Q L N < α) ∧
    ∀ (n₀ : ℕ) (r₀ : ℝ), Inv n₀ (1, r₀) →
      HasSum (fun i => t (n₀ + i) (g n₀ r₀ (n₀ + i))) r₀ :=
  ⟨exists_prefix hα, fun _ _ h₀ => hasSum_tail h₀⟩

/-- info: 'ErdosSwarm.Results.erdos_270_variants_every_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_270_variants_every_value

/-- info: 'ErdosSwarm.Erdos270EveryValue.every_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos270EveryValue.every_value
