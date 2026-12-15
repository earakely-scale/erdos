import ErdosSwarm

/-!
# Check: Erdős #357, `erdos_357.variants.weisenberg`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos357/CheckWeisenberg.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos357.erdos_357.variants.weisenberg :=
  ErdosSwarm.Results.erdos_357_variants_weisenberg

-- The same statement, written out token for token as in FC 357.lean.
section Literal

namespace Erdos357

open Filter Asymptotics

example : ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n in atTop, (2 + o n) * √n ≤ f n :=
  ErdosSwarm.Results.erdos_357_variants_weisenberg

end Erdos357

end Literal

section Steps

open ErdosSwarm.Erdos357

-- The construction: `2s − 2 ≤ f n` whenever `1 ≤ s` and `s² ≤ n`.
example (n s : ℕ) (hs : 1 ≤ s) (hsn : s ^ 2 ≤ n) : 2 * s - 2 ≤ Erdos357.f n := le_f n s hs hsn

-- The run-sum formula.
example (c u v : ℕ) (huv : u ≤ v) :
    2 * ∑ j ∈ Finset.Icc u v, ((c : ℤ) + j) = ((v : ℤ) - u + 1) * (2 * c + u + v) :=
  two_mul_sum_Icc c u v huv

-- The distinctness criterion for the top run `c, c + 1, …, c + k − 1`.
example (c k : ℕ) (hc : 1 ≤ c) (h : ∀ L : ℕ, (k : ℤ) * L < L ^ 2 + L + c) :
    Erdos357.HasDistinctSums (fun i : Fin k => (c : ℤ) + (i : ℕ)) :=
  hasDistinctSums c k hc h

-- Instances: `f 100 ≥ 18` (the run 83, …, 100) and `f 10000 ≥ 198`.
example : 18 ≤ Erdos357.f 100 := le_f 100 10 (by norm_num) (by norm_num)
example : 198 ≤ Erdos357.f 10000 := le_f 10000 100 (by norm_num) (by norm_num)

-- The set defining `f n` is bounded by `n`.
example (n : ℕ) : BddAbove {k : ℕ | ∃ a : Fin k → ℤ,
    Set.range a ⊆ Set.Icc 1 n ∧ StrictMono a ∧ Erdos357.HasDistinctSums a} := bddAbove n

end Steps

/-- info: 'ErdosSwarm.Results.erdos_357_variants_weisenberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_357_variants_weisenberg

/-- info: 'ErdosSwarm.Erdos357.le_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos357.le_f
