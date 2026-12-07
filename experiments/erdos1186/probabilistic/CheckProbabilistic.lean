import ErdosSwarm

/-!
Fixture for Erdős #1186, `erdos_1186.variants.probabilistic` (`δ_k ≤ 1 / ((k - 1) 2^k)`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Finset

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1186.erdos_1186.variants.probabilistic :=
  ErdosSwarm.Results.erdos_1186_variants_probabilistic

/-- The same statement, written out literally. -/
example (k : ℕ) (hk : 2 ≤ k) : Erdos1186.δ k ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) :=
  ErdosSwarm.Results.erdos_1186_variants_probabilistic k hk

/-- `δ` is the FC liminf, unchanged. -/
example (k : ℕ) : Erdos1186.δ k =
    Filter.atTop.liminf (fun n : ℕ ↦ (Erdos1186.minMonoCount k n : ℝ) / (n : ℝ) ^ 2) := rfl

/-- Instances: `δ_2 ≤ 1/4`, `δ_3 ≤ 1/16`, `δ_4 ≤ 1/48`. -/
example : Erdos1186.δ 2 ≤ 1 / 4 := by
  have h := ErdosSwarm.Erdos1186.Random.delta_le 2 le_rfl
  norm_num at h
  linarith

example : Erdos1186.δ 3 ≤ 1 / 16 := by
  have h := ErdosSwarm.Erdos1186.Random.delta_le 3 (by norm_num)
  norm_num at h
  linarith

example : Erdos1186.δ 4 ≤ 1 / 48 := by
  have h := ErdosSwarm.Erdos1186.Random.delta_le 4 (by norm_num)
  norm_num at h
  linarith

/-- `progs` is the index set of `monoCount`: with one colour every progression counts. -/
example : #(ErdosSwarm.Erdos1186.Random.progs 3 5) = 4 := by decide

example : Erdos1186.monoCount 3 5 (fun _ => true) =
    #(ErdosSwarm.Erdos1186.Random.progs 3 5) := by decide

example (k n : ℕ) (c : ℕ → Bool) : Erdos1186.monoCount k n c =
    #{p ∈ ErdosSwarm.Erdos1186.Random.progs k n | ∀ i < k, c (p.1 + i * p.2) = c p.1} :=
  ErdosSwarm.Erdos1186.Random.monoCount_eq_card_filter k n c

/-- Counting progressions at `k = 3`, `n = 10`: `2 · 2 · 20 ≤ 10 · 9`. -/
example : #(ErdosSwarm.Erdos1186.Random.progs 3 10) = 20 := by decide

example : 2 * (3 - 1) * #(ErdosSwarm.Erdos1186.Random.progs 3 10) ≤ 10 * (10 - 1) :=
  ErdosSwarm.Erdos1186.Random.two_mul_card_progs_le (by norm_num) 10

/-- The averaging step and the finite bound at `k = 3`, `n = 9`: `16 · A(9; 3) ≤ 81`. -/
example : 2 ^ 9 * Erdos1186.minMonoCount 3 9 ≤
    #(ErdosSwarm.Erdos1186.Random.progs 3 9) * (2 * 2 ^ (9 - 3)) :=
  ErdosSwarm.Erdos1186.Random.pow_mul_minMonoCount_le 3 9

example : Erdos1186.minMonoCount 3 9 ≤ 5 := by
  have h := ErdosSwarm.Erdos1186.Random.minMonoCount_mul_le (k := 3) (n := 9) (by norm_num)
    (by norm_num)
  norm_num at h
  omega

/-- A single colouring witnesses `A(8; 3) = 0` (van der Waerden: `W(3; 2) = 9`). -/
example : Erdos1186.minMonoCount 3 8 = 0 := by
  have h := Erdos1186.minMonoCount_le 3 8 (fun x => decide (x ∈ ({1, 2, 5, 6} : Finset ℕ)))
  have h0 : Erdos1186.monoCount 3 8 (fun x => decide (x ∈ ({1, 2, 5, 6} : Finset ℕ))) = 0 := by
    decide
  omega

#print axioms ErdosSwarm.Results.erdos_1186_variants_probabilistic
#print axioms ErdosSwarm.Erdos1186.Random.minMonoCount_mul_le
