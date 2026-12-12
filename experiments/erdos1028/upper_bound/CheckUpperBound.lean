import ErdosSwarm

/-!
Root-only fixture for Erdős #1028 `variants.upper_bound` (module `ErdosSwarm/Erdos1028Upper.lean`).
-/

open Filter Asymptotics
open Erdos1028

/-- FC `erdos_1028.variants.upper_bound` (FormalConjectures/ErdosProblems/1028.lean:78-79),
restated token for token and proved from the export. -/
example :
    (fun n => (H n : ℝ)) ≪ (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  ErdosSwarm.Erdos1028.upper_bound

/-- The same statement, from the one-line Results export. -/
example :
    (fun n => (H n : ℝ)) ≪ (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  ErdosSwarm.Results.erdos_1028_variants_upper_bound

/-- The explicit constant: `H n ≤ 5 n^{3/2}` for every `n ≥ 1`. -/
example (n : ℕ) (hn : 1 ≤ n) : (H n : ℝ) ≤ 5 * (n : ℝ) ^ (3 / 2 : ℝ) :=
  ErdosSwarm.Erdos1028.H_le n hn

/-- Both accepted bounds together: `n / 4 ≤ H n ≤ 5 n^{3/2}` for `n ≥ 6`. -/
example (n : ℕ) (hn : 6 ≤ n) :
    (n : ℝ) / 4 ≤ (H n : ℝ) ∧ (H n : ℝ) ≤ 5 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨?_, ErdosSwarm.Erdos1028.H_le n (by omega)⟩
  have := ErdosSwarm.Erdos1028.n_le_four_mul_H hn
  have h : (n : ℝ) ≤ 4 * (H n : ℝ) := by exact_mod_cast this
  linarith

/-- An instance of the ceiling bound: at `n = 4`, `⌈4 · 4 · √4⌉₊ = 32`, so `H 4 ≤ 32`. -/
example : H 4 ≤ 32 := by
  have h := ErdosSwarm.Erdos1028.H_le_ceil 4 (by norm_num)
  have hs : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  have hc : ⌈4 * ((4 : ℕ) : ℝ) * 2⌉₊ = 32 := by
    rw [show 4 * ((4 : ℕ) : ℝ) * 2 = ((32 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rwa [hc] at h

/-- info: 'ErdosSwarm.Results.erdos_1028_variants_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1028_variants_upper_bound

/-- info: 'ErdosSwarm.Erdos1028.H_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1028.H_le
