import ErdosSwarm

/-!
# Checks for the infima of admissible constants in Erdős #652
-/

open Erdos652 ErdosSwarm.Erdos652.AlphaMono Filter

example {k : ℕ} {a : ℝ} : AdmissibleConstant (k + 1) a → AdmissibleConstant k a :=
  admissibleConstant_of_succ

example (k : ℕ) : 0 ≤ sInf {a : ℝ | AdmissibleConstant k a} := alpha_nonneg k

example : Monotone (fun k : ℕ => sInf {a : ℝ | AdmissibleConstant k a}) := alpha_mono

example : sInf {a : ℝ | AdmissibleConstant 0 a} = 0 := alpha_zero

example : alpha 1 = 0 := alpha_one

example : AdmissibleConstant 1 (1 / 100 : ℝ) := admissibleConstant_one_iff.mpr (by norm_num)

example : ¬ AdmissibleConstant 1 0 := admissibleConstant_one_iff.not.mpr (lt_irrefl _)

example : Tendsto (fun k : ℕ => sInf {a : ℝ | AdmissibleConstant k a}) atTop atTop ↔
    ∀ C : ℝ, ∃ k, C ≤ sInf {a : ℝ | AdmissibleConstant k a} := erdos_652_iff

example : (type_of% @_root_.Erdos652.erdos_652) ↔ ∀ C : ℝ, ∃ k, C ≤ alpha k := erdos_652_iff

example : alpha 3 ≤ alpha 7 := alpha_mono (by decide : 3 ≤ 7)

example : 0 ≤ alpha 1 ∧ alpha 1 ≤ 4 :=
  ⟨alpha_nonneg 1, (ErdosSwarm.Erdos652.alpha_le 1).trans (by norm_num)⟩

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.admissibleConstant_of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admissibleConstant_of_succ

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.alpha_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alpha_nonneg

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.alpha_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alpha_mono

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.alpha_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alpha_zero

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.admissibleConstant_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admissibleConstant_one_iff

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.alpha_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alpha_one

/-- info: 'ErdosSwarm.Erdos652.AlphaMono.erdos_652_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_652_iff
