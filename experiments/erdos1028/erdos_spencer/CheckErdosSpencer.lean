import ErdosSwarm

/-!
Root-only fixture for Erdős #1028 `variants.erdos_spencer`
(module `ErdosSwarm/Erdos1028Spencer.lean`).
-/

open Filter Asymptotics
open Erdos1028

/-- FC `erdos_1028.variants.erdos_spencer` (FormalConjectures/ErdosProblems/1028.lean:84-85),
restated token for token and proved from the export. -/
example :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ≪ (fun n => (H n : ℝ)) :=
  ErdosSwarm.Erdos1028.erdos_spencer

/-- The same statement, from the one-line Results export. -/
example :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ≪ (fun n => (H n : ℝ)) :=
  ErdosSwarm.Results.erdos_1028_variants_erdos_spencer

/-- The explicit constant: `n^{3/2} ≤ 86 · H n` for every `n ≥ 2`. -/
example (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 86 * (H n : ℝ) :=
  ErdosSwarm.Erdos1028.rpow_le_H hn

/-- The first case: `H 2 ≥ 1` (a single pair always has imbalance `1`). -/
example : 1 ≤ H 2 := by
  have h := ErdosSwarm.Erdos1028.rpow_le_H (n := 2) le_rfl
  have hpos : (0 : ℝ) < (2 : ℕ) ^ (3 / 2 : ℝ) := by positivity
  by_contra hlt
  have h0 : H 2 = 0 := by omega
  rw [h0] at h
  push_cast at h hpos
  linarith

/-- Together with the accepted lower bound: `n / 4 ≤ H n` and `n^{3/2} ≤ 86 · H n` for `n ≥ 6`. -/
example (n : ℕ) (hn : 6 ≤ n) :
    (n : ℝ) / 4 ≤ (H n : ℝ) ∧ (n : ℝ) ^ (3 / 2 : ℝ) ≤ 86 * (H n : ℝ) := by
  refine ⟨?_, ErdosSwarm.Erdos1028.rpow_le_H (by omega)⟩
  have h : (n : ℝ) ≤ 4 * (H n : ℝ) := by exact_mod_cast ErdosSwarm.Erdos1028.n_le_four_mul_H hn
  linarith

/-- The moments at `m = 3` with all weights `1`: over the 8 sign vectors the sums are
`±3` (twice) and `±1` (six times), so `∑ S² = 24 = 3 · 2³` and `∑ S⁴ = 168 = (3·3² − 2·3) · 2³`. -/
example : ∑ T ∈ ({1, 2, 3} : Finset ℕ).powerset,
    ErdosSwarm.Erdos1028.linSum (fun _ => 1) {1, 2, 3} T ^ 2 = 24 := by decide
example : ∑ T ∈ ({1, 2, 3} : Finset ℕ).powerset,
    ErdosSwarm.Erdos1028.linSum (fun _ => 1) {1, 2, 3} T ^ 4 = 168 := by decide
example : ∑ T ∈ ({1, 2, 3} : Finset ℕ).powerset,
    ErdosSwarm.Erdos1028.linSum (fun _ => 1) {1, 2, 3} T ^ 2 = 3 * 2 ^ 3 :=
  ErdosSwarm.Erdos1028.sum_linSum_sq (fun _ => 1) (fun _ => by norm_num) {1, 2, 3}
example : ∑ T ∈ ({1, 2, 3} : Finset ℕ).powerset,
    ErdosSwarm.Erdos1028.linSum (fun _ => 1) {1, 2, 3} T ^ 4 = (3 * 3 ^ 2 - 2 * 3) * 2 ^ 3 :=
  ErdosSwarm.Erdos1028.sum_linSum_pow_four (fun _ => 1) (fun _ => by norm_num) {1, 2, 3}

/-- The pointwise inequality is tight at `|x| = t`: `3 · 1 · 1 = 2 · 1 · 1 + 1`. -/
example : 3 * (1 : ℝ) ^ 2 * 1 ^ 2 ≤ 2 * 1 ^ 3 * |(1 : ℝ)| + 1 ^ 4 :=
  ErdosSwarm.Erdos1028.three_mul_sq_le 1 1 zero_le_one

/-- `pairSum_union` on `A = {1, 2}`, `B = {3}` with the colouring `x + y`. -/
example : ErdosSwarm.Erdos1028.pairSum (fun x y => (x + y : ℤ)) ({1, 2} ∪ {3}) =
    ErdosSwarm.Erdos1028.pairSum (fun x y => (x + y : ℤ)) {1, 2} +
      ErdosSwarm.Erdos1028.pairSum (fun x y => (x + y : ℤ)) {3} +
      ∑ a ∈ ({1, 2} : Finset ℕ), ∑ b ∈ ({3} : Finset ℕ), (a + b : ℤ) :=
  ErdosSwarm.Erdos1028.pairSum_union _ _ _ (by decide)

/-- info: 'ErdosSwarm.Erdos1028.erdos_spencer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1028.erdos_spencer

/-- info: 'ErdosSwarm.Results.erdos_1028_variants_erdos_spencer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1028_variants_erdos_spencer
