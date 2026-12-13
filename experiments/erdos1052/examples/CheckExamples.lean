import ErdosSwarm

/-!
# Check: Erdős #1052, FC test values `87360` and `146361946186458562560000`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1052/examples/CheckExamples.lean`
-/

-- The FC statements, taken verbatim by `type_of%`, from the Results exports.
example : type_of% @_root_.Erdos1052.isUnitaryPerfect_87360 :=
  ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_87360
example : type_of% @_root_.Erdos1052.isUnitaryPerfect_146361946186458562560000 :=
  ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_146361946186458562560000

-- The same, from the module.
example : type_of% @_root_.Erdos1052.isUnitaryPerfect_87360 :=
  ErdosSwarm.Erdos1052.isUnitaryPerfect_87360_fc
example : type_of% @_root_.Erdos1052.isUnitaryPerfect_146361946186458562560000 :=
  ErdosSwarm.Erdos1052.isUnitaryPerfect_146361946186458562560000_fc

namespace Erdos1052

-- FC 1052.lean's two statements, token for token.
example : IsUnitaryPerfect 87360 := ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_87360

example : IsUnitaryPerfect 146361946186458562560000 :=
  ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_146361946186458562560000

-- Unfolded: the proper unitary divisors sum to `n`.
example : ∑ i ∈ properUnitaryDivisors 87360, i = 87360 :=
  ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_87360.1

-- Both are even, as `erdos_1052_even` requires.
example : Even 87360 ∧ Even 146361946186458562560000 :=
  ⟨ErdosSwarm.Results.erdos_1052_even _ ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_87360,
    ErdosSwarm.Results.erdos_1052_even _
      ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_146361946186458562560000⟩

end Erdos1052

section Usigma

open ErdosSwarm.Erdos1052

-- The `σ*` values behind them.
example : usigma 87360 = 174720 := usigma_87360
example : usigma 146361946186458562560000 = 292723892372917125120000 :=
  usigma_146361946186458562560000

-- `σ*(n) = 2n` gives unitary perfect, e.g. for `6`.
example : Erdos1052.IsUnitaryPerfect 6 := isUnitaryPerfect_of_usigma (by norm_num) (by decide)

-- The factorizations used.
example : 87360 = 2 ^ 6 * 3 * 5 * 7 * 13 := by norm_num
example : 146361946186458562560000 =
    2 ^ 18 * 3 * 5 ^ 4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313 := by norm_num
example : (1 + 2 ^ 18) * 4 * (1 + 5 ^ 4) * 8 * 12 * 14 * 20 * 38 * 80 * 110 * 158 * 314 =
    2 * 146361946186458562560000 := by norm_num

-- One splitting step: `σ*(2 ^ 6 · 1365) = 65 · σ*(1365)`.
example : usigma 87360 = (1 + 64) * usigma 1365 :=
  usigma_split (k := 6) Nat.prime_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Usigma

/--
info: 'ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_87360' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_87360

/--
info: 'ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_146361946186458562560000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1052_isUnitaryPerfect_146361946186458562560000
