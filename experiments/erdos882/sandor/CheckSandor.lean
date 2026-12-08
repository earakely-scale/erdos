import ErdosSwarm

/-!
# Fixture for Erdős #882 `sandor` (Sándor's subset-sum antichain)

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows. It runs the binary digit sum
lemmas the proof uses on small cases, and checks the antichain property by enumeration for
`m ≤ 4`.
-/

open ErdosSwarm.Erdos882

/-- The Results entry and the literal FC statement. -/
example : type_of% @_root_.Erdos882.erdos_882.variants.sandor :=
  ErdosSwarm.Results.erdos_882_variants_sandor

open Finset Erdos882 in
example (m : ℕ) (hm : 1 ≤ m) :
    IsSubsetSumAntichain ((Finset.range m).image (fun i => 2 ^ i + m * 2 ^ m)) :=
  sandor m hm

/-- Digit sums: `binSum 6 = 2`, `binSum 7 = 3`, and `binSum (3·7) = binSum 21 = 3 ≤ 2·3`. -/
example : binSum 6 = 2 ∧ binSum 7 = 3 ∧ binSum 21 = 3 := by decide +kernel
example : binSum (3 * 7) ≤ binSum 3 * binSum 7 := binSum_mul_le 3 7
example : binSum 3 < 3 := binSum_lt_self (by norm_num)

/-- The binary part of a subset sum has digit sum `|T|`. -/
example : binSum (∑ i ∈ ({0, 2, 5} : Finset ℕ), 2 ^ i) = 3 := binSum_sum_two_pow _

/-- `m = 3`: the set is `{25, 26, 28}` with `M = 3·2³ = 24`. -/
example : (Finset.range 3).image (fun i => 2 ^ i + 3 * 2 ^ 3) = {25, 26, 28} := by decide

/-- Enumeration for `m ≤ 4`, over the powerset (independent of the proof). -/
example : ∀ m ∈ Finset.Icc 1 4,
    ∀ S₁ ∈ ((Finset.range m).image (fun i => 2 ^ i + m * 2 ^ m)).powerset,
    ∀ S₂ ∈ ((Finset.range m).image (fun i => 2 ^ i + m * 2 ^ m)).powerset,
      S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ → ¬ (∑ a ∈ S₁, a) ∣ (∑ a ∈ S₂, a) := by
  decide +kernel

/-- The offset `m·2^m` is needed: without it, `{1, 2}` has `1 ∣ 2`. -/
example : ¬ Erdos882.IsSubsetSumAntichain {1, 2} := fun h =>
  h {1} (by decide) {2} (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms sandor
#print axioms ErdosSwarm.Results.erdos_882_variants_sandor
#print axioms binSum_mul_le
#print axioms binSum_sum_two_pow
