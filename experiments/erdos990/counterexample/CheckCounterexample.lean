import ErdosSwarm

/-!
# Check: Erdős #990, the counterexample variant and the proof of FC's `erdos_990`

FC's `erdos_990` says no constant `C` works, so it is a disproof of the conjecture.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos990/counterexample/CheckCounterexample.lean`
-/

open Polynomial

namespace ErdosSwarm.Erdos990

-- FC's `variants.counterexample`, written out in full.
example : ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧
    _root_.Erdos990.M f < 3 ∧ ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 :=
  erdos_990_counterexample

-- FC's `erdos_990`, written out in full: no constant `C` works.
example : ¬ ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * Real.pi →
    |(_root_.Erdos990.rootArgCount f (Set.Icc α β) : ℝ) -
        (β - α) / (2 * Real.pi) * (f.natDegree : ℝ)| ≤
      C * Real.sqrt ((f.support.card : ℝ) * Real.log (_root_.Erdos990.M f)) :=
  erdos_990

-- The same through `type_of%`, and the Results exports.
example : type_of% @_root_.Erdos990.erdos_990.variants.counterexample :=
  ErdosSwarm.Results.erdos_990_variants_counterexample
example : type_of% @_root_.Erdos990.erdos_990 := ErdosSwarm.Results.erdos_990

-- Both FC statements written out in full, proved from the Results exports.
example : ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧
    _root_.Erdos990.M f < 3 ∧ ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 :=
  ErdosSwarm.Results.erdos_990_variants_counterexample
example : ¬ ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * Real.pi →
    |(_root_.Erdos990.rootArgCount f (Set.Icc α β) : ℝ) -
        (β - α) / (2 * Real.pi) * (f.natDegree : ℝ)| ≤
      C * Real.sqrt ((f.support.card : ℝ) * Real.log (_root_.Erdos990.M f)) :=
  ErdosSwarm.Results.erdos_990

-- The general bound: a positive real root with `M < 3` for any well-separated exponent set.
example {s : Finset ℕ} (hs : s.Nonempty) (h0 : 0 ∈ s) (h1 : 1 ∈ s) {L : ℕ}
    (hLs : 100 * s.card ≤ L) (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) {B : ℝ}
    (hB : ∀ i ∈ s, (i : ℝ) ≤ B) (hc : 2 * B ^ (s.card - 1) ≤ (51 / 50 : ℝ) ^ L) :
    ∃ x : ℝ, 0 < x ∧ _root_.Erdos990.M (extremal s (x : ℂ)) < 3 :=
  exists_M_lt_three hs h0 h1 hLs hsep hB hc

-- The exponent sets `{0} ∪ {L ^ j : j < k}`.
example : expSet 10 3 = {0, 1, 10, 100} := by decide
example : (expSet 4 5).card = 6 := card_expSet (by norm_num) 5

/--
info: 'ErdosSwarm.Erdos990.erdos_990_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.erdos_990_counterexample

/--
info: 'ErdosSwarm.Erdos990.erdos_990' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.erdos_990

/--
info: 'ErdosSwarm.Erdos990.exists_M_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.exists_M_lt_three

end ErdosSwarm.Erdos990
