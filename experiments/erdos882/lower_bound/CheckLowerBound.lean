import ErdosSwarm

/-!
# Fixture for Erdős #882 `lower_bound` and `lower_bound_explicit` (the ELRSS construction)

This file imports only the root (`import ErdosSwarm`). It checks that both Results entries have
exactly FC's types and that the literal FC statements follow. It runs the digit-sum lemmas of
the proof on small cases, checks the antichain property of `A m` by enumeration for `m ≤ 4`,
and evaluates the explicit bound at `n = 2` and `n = 8`.
-/

open ErdosSwarm.Erdos882

/-- The Results entries. -/
example : type_of% @_root_.Erdos882.erdos_882.variants.lower_bound :=
  ErdosSwarm.Results.erdos_882_variants_lower_bound
example : type_of% @_root_.Erdos882.erdos_882.variants.lower_bound_explicit :=
  ErdosSwarm.Results.erdos_882_variants_lower_bound_explicit

-- The literal FC statements (FC 882.lean, `open Finset` / `namespace Erdos882`).

open Finset

namespace Erdos882

example (m : ℕ) : IsSubsetSumAntichain (A m) :=
  ErdosSwarm.Erdos882.lower_bound m

example (n : ℕ) (hn : 0 < n) :
    Real.logb 2 n - 1 < (maxAntichainCard n : ℝ) :=
  ErdosSwarm.Erdos882.lower_bound_explicit n hn

end Erdos882

/-- `A 3 = {7, 6, 4}`, and its seven subset sums `4, 6, 7, 10, 11, 13, 17` form an antichain. -/
example : Erdos882.A 3 = {4, 6, 7} := by decide

/-- Enumeration for `m ≤ 4`, over the powerset (independent of the proof). -/
example : ∀ m ∈ Finset.range 5,
    ∀ S₁ ∈ (Erdos882.A m).powerset, ∀ S₂ ∈ (Erdos882.A m).powerset,
      S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ → ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a) := by
  decide +kernel

/-- Digit sums used in the proof: appending bits above `2^3`, and `x - binSum x` monotone. -/
example : binSum (5 + 2 ^ 3 * 3) = binSum 5 + binSum 3 := binSum_add_two_pow_mul (by norm_num) 3
example : binSum 29 = 4 := by decide +kernel
example : 6 - binSum 6 ≤ 7 - binSum 7 := sub_binSum_mono (by norm_num)
example : 3 - binSum 3 < 6 - binSum 6 := sub_binSum_lt_of_two_mul_le (by norm_num) (by norm_num)

/-- The case `|T₁| = 1` is where `2q ≤ t` is needed: e.g. `s₁ = 2^3 - 2^2 = 4` and `t = 3`
give `12 = 2·8 - 4`, which is the sum `8 - 2 + 8 - 2`, a repeated element, not a subset. -/
example : ¬ (∃ S ⊆ Erdos882.A 3, ∑ a ∈ S, a = 12) := by decide +kernel

/-- The explicit bound at `n = 2` and `n = 8`: `maxAntichainCard 2 > 0` and
`maxAntichainCard 8 > 2`. -/
example : (0 : ℝ) < Erdos882.maxAntichainCard 2 := by
  have := lower_bound_explicit 2 (by norm_num)
  have h2 : Real.logb 2 (2 : ℕ) = 1 := by simp
  rw [h2] at this
  linarith
example : (2 : ℝ) < Erdos882.maxAntichainCard 8 := by
  have := lower_bound_explicit 8 (by norm_num)
  have h8 : Real.logb 2 (8 : ℕ) = 3 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]
    simp
  rw [h8] at this
  linarith

#print axioms lower_bound
#print axioms lower_bound_explicit
#print axioms ErdosSwarm.Results.erdos_882_variants_lower_bound
#print axioms ErdosSwarm.Results.erdos_882_variants_lower_bound_explicit
