import ErdosSwarm

/-!
Root-only fixture for Erdős #1028 `variants.lower_bound` (module `ErdosSwarm/Erdos1028Lower.lean`).
-/

open Filter Asymptotics
open Erdos1028

/-- FC `erdos_1028.variants.lower_bound` (FormalConjectures/ErdosProblems/1028.lean:70-71),
restated token for token and proved from the export. -/
example :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ) :=
  ErdosSwarm.Erdos1028.lower_bound

/-- The same statement, from the one-line Results export. -/
example :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ) :=
  ErdosSwarm.Results.erdos_1028_variants_lower_bound

/-- The first case of the bound: `H 6 ≥ 2`. -/
example : 2 ≤ H 6 := by
  have := ErdosSwarm.Erdos1028.n_le_four_mul_H (n := 6) (by norm_num)
  omega

/-- The pentagon colouring of `{1, …, 5}`: the 5-cycle `1-2-3-4-5-1` gets `+1`, the
pentagram `-1`. -/
def pentagon (x y : ℕ) : ℤ := if y - x = 1 ∨ y - x = 4 then 1 else -1

/-- Every subset of `{1, …, 5}` has imbalance at most `1` under the pentagon colouring. -/
theorem pentagon_imbalance_le :
    ∀ X ∈ (Finset.Icc 1 5).powerset, imbalance pentagon X ≤ 1 := by
  decide +kernel

/-- So `H 5 ≤ 1`: the cutoff `n ≥ 6` cannot be dropped. -/
theorem H_five_le_one : H 5 ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨pentagon, fun x y => ?_, fun X hX => pentagon_imbalance_le X
    (Finset.mem_powerset.2 hX)⟩
  unfold pentagon
  split_ifs <;> simp

example : ¬ ((5 : ℕ) : ℝ) / 4 ≤ (H 5 : ℝ) := by
  have h : (H 5 : ℝ) ≤ 1 := by exact_mod_cast H_five_le_one
  intro h'
  push_cast at h'
  linarith

/-- info: 'ErdosSwarm.Results.erdos_1028_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1028_variants_lower_bound

/-- info: 'ErdosSwarm.Erdos1028.n_le_four_mul_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1028.n_le_four_mul_H
