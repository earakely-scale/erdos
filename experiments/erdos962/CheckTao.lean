import ErdosSwarm

/-!
# Check: Erdős #962, `erdos_962.variants.tao_upper_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos962/CheckTao.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos962.erdos_962.variants.tao_upper_bound :=
  ErdosSwarm.Results.erdos_962_variants_tao_upper_bound

-- The same statement, written out token for token as in FC 962.lean.
section Literal

open Filter Real

namespace Erdos962

example :
    ∃ ε : ℕ → ℝ,
      (∀ δ > 0, ∀ᶠ n in atTop, |ε n| < δ) ∧
      ∀ᶠ n : ℕ in atTop,
          (k n : ℝ) ≤ (1 + ε n) * sqrt n :=
  ErdosSwarm.Results.erdos_962_variants_tao_upper_bound

end Erdos962

end Literal

section Steps

open ErdosSwarm.Erdos962 _root_.Erdos962

-- The window bound: a witness for `k` below `n` forces `k² ≤ n`.
example (n k : ℕ) (h : Erdos962Prop n k) : k ^ 2 ≤ n := sq_le_of_prop h

-- Hence `k(n)² ≤ n` and `k(n) ≤ √n` for every `n` (no `o(1)` term).
example (n : ℕ) : k n ^ 2 ≤ n := k_sq_le n
example (n : ℕ) : (k n : ℝ) ≤ Real.sqrt n := k_le_sqrt n

-- The bound is attained at `n = 4`: `m = 4` gives `5 = 5` and `6 = 2 · 3`, both with a prime
-- factor `> 2`, so `k 4 = 2 = √4`.
theorem prop_four_two : Erdos962Prop 4 2 := by
  refine ⟨4, le_rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hi
  interval_cases i
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩

open scoped Classical in
example : k 4 = 2 :=
  le_antisymm (by nlinarith [k_sq_le 4]) (Nat.le_findGreatest (by norm_num) prop_four_two)

-- Instances of the bound.
example : k 100 ≤ 10 := by nlinarith [k_sq_le 100]
example : k 10000 ≤ 100 := by nlinarith [k_sq_le 10000]

end Steps

/-- info: 'ErdosSwarm.Results.erdos_962_variants_tao_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_962_variants_tao_upper_bound

/-- info: 'ErdosSwarm.Erdos962.sq_le_of_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos962.sq_le_of_prop

/-- info: 'ErdosSwarm.Erdos962.k_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos962.k_le_sqrt
