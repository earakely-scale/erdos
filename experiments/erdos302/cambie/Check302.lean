import ErdosSwarm
import ErdosSwarm.Results

/-!
# Fixture for `ErdosSwarm.Erdos302Cambie`

Run from the repository root, after the root build:
`lake env lean -DwarningAsError=true experiments/erdos302/cambie/Check302.lean`

FC `302.lean`'s `parts.ii` and `variants.lower_five_eighths`, checked against `type_of%` by `rfl`
and restated token for token; the Results exports; the bound `5 N ≤ 8 f N` behind them; and the
axioms, pinned.
-/

namespace Erdos302

open Filter Finset
open scoped Topology

example : (type_of% @Erdos302.erdos_302.parts.ii) =
    ∀ (f : ℕ → ℕ), (∀ N, IsMaxNoTripleCard N (f N)) →
      ¬ Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 ((1 : ℝ) / 2)) := rfl

example : (type_of% @Erdos302.erdos_302.variants.lower_five_eighths) =
    ∀ (f : ℕ → ℕ), (∀ N, IsMaxNoTripleCard N (f N)) →
      ∀ (ε : ℝ), 0 < ε →
      ∀ᶠ N : ℕ in atTop, ((5 : ℝ) / 8 - ε) * N ≤ f N := rfl

-- FC's two headers, token for token, proved by the Results exports.
example (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    ¬ Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 ((1 : ℝ) / 2)) :=
  ErdosSwarm.Results.erdos_302_parts_ii f hf

example (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((5 : ℝ) / 8 - ε) * N ≤ f N :=
  ErdosSwarm.Results.erdos_302_variants_lower_five_eighths f hf ε hε

example : type_of% @Erdos302.erdos_302.parts.ii :=
  ErdosSwarm.Results.erdos_302_parts_ii

example : type_of% @Erdos302.erdos_302.variants.lower_five_eighths :=
  ErdosSwarm.Results.erdos_302_variants_lower_five_eighths

-- Cambie's set has no triple, and `5 N ≤ 8 f N` holds for every `N`, not only eventually.
example (N : ℕ) : NoUnitFractionTriple (ErdosSwarm.Erdos302.cambie N) :=
  ErdosSwarm.Erdos302.noTriple N

example (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) (N : ℕ) : (5 : ℝ) * N ≤ 8 * f N :=
  ErdosSwarm.Erdos302.five_le f hf N

end Erdos302

/--
info: 'ErdosSwarm.Results.erdos_302_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_302_parts_ii

/--
info: 'ErdosSwarm.Results.erdos_302_variants_lower_five_eighths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_302_variants_lower_five_eighths
