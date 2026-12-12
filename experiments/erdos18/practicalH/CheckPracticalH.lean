import ErdosSwarm

/-! Check the #18 `practicalH_7200` result: FC 18.lean:170 restated token for token and proved
from the Results export, the witness for the hard value, the search that rules out five parts,
and the axioms. -/

open Erdos18

-- FC 18.lean:170, token for token.
example : practicalH 7200 = 6 := ErdosSwarm.Results.erdos_18_practicalH_7200

-- The same via `type_of%`, from the module and from Results.
example : type_of% @_root_.Erdos18.practicalH_7200 := ErdosSwarm.Erdos18.practicalH_7200
example : type_of% @_root_.Erdos18.practicalH_7200 := ErdosSwarm.Results.erdos_18_practicalH_7200

-- Greedy's representation of the hard value uses six divisors.
example : ErdosSwarm.Erdos18.greedy ErdosSwarm.Erdos18.divs7200 6667 =
    [3600, 2400, 600, 60, 6, 1] := by decide

-- The search finds it with six parts and rules out five.
example : ErdosSwarm.Erdos18.reach ErdosSwarm.Erdos18.divs7200 6 6667 = true := by decide +kernel
example : ErdosSwarm.Erdos18.reach ErdosSwarm.Erdos18.divs7200 5 6667 = false := by decide +kernel

-- The upstream small cases agree with the reduction: `h(12) = 3` with hard value `11`.
example : practicalH 12 = 3 :=
  ErdosSwarm.Erdos18.practicalH_eq_of_check 12 3 11 [12, 6, 4, 3, 2, 1] (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by decide +kernel)

/-- info: 'ErdosSwarm.Results.erdos_18_practicalH_7200' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_18_practicalH_7200

/-- info: 'ErdosSwarm.Erdos18.practicalH_eq_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos18.practicalH_eq_of_check
