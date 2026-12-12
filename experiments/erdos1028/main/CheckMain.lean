import ErdosSwarm

/-!
Root-only fixture for Erdős #1028 `erdos_1028` (module `ErdosSwarm/Erdos1028Main.lean`).
-/

open Filter Asymptotics
open Erdos1028

/-- FC `erdos_1028` (FormalConjectures/ErdosProblems/1028.lean:61-63), restated token for token
and proved from the export. -/
example :
    (fun n => (H n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) :=
  ErdosSwarm.Erdos1028.erdos_1028

/-- The same statement, from the one-line Results export. -/
example :
    (fun n => (H n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) :=
  ErdosSwarm.Results.erdos_1028

/-- The same statement, assembled from the two Results exports. -/
example :
    (fun n => (H n : ℝ)) =Θ[atTop]
      fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) :=
  ⟨ErdosSwarm.Results.erdos_1028_variants_upper_bound,
    ErdosSwarm.Results.erdos_1028_variants_erdos_spencer⟩

/-- The explicit sandwich at `n = 4`: `4^{3/2} = 8`, so `8/86 ≤ H 4 ≤ 40`. -/
example : (8 : ℝ) / 86 ≤ (H 4 : ℝ) ∧ (H 4 : ℝ) ≤ 40 := by
  have h := ErdosSwarm.Erdos1028.rpow_div_le_H_le (n := 4) (by norm_num)
  have h8 : ((4 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8] at h
  constructor <;> linarith [h.1, h.2]

/-- info: 'ErdosSwarm.Erdos1028.erdos_1028' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1028.erdos_1028

/-- info: 'ErdosSwarm.Results.erdos_1028' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1028
