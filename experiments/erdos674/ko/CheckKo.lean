import ErdosSwarm

/-!
# Check: Erdős #674, `erdos_674` and `erdos_674.variants.infinite`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos674/ko/CheckKo.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos674.erdos_674 := ErdosSwarm.Results.erdos_674
example : type_of% @_root_.Erdos674.erdos_674.variants.infinite :=
  ErdosSwarm.Results.erdos_674_variants_infinite

-- The same statements, written out token for token as in FC 674.lean:45 and :53.
section Literal

open Erdos674

example : solutionSet.Nonempty := ErdosSwarm.Results.erdos_674
example : solutionSet.Infinite := ErdosSwarm.Results.erdos_674_variants_infinite

end Literal

-- `solutionSet` unfolded.
example : Erdos674.solutionSet =
    {(x, y, z) | 1 < x ∧ 1 < y ∧ 1 < z ∧ x ^ x * y ^ y = z ^ z} := rfl

-- The example from FC's docstring is a solution, and its exponents of `2` and `3` balance:
-- `12 x + 8 y = 11 z` and `6 x + 8 y = 7 z`.
example : (2 ^ 12 * 3 ^ 6, 2 ^ 8 * 3 ^ 8, 2 ^ 11 * 3 ^ 7) ∈ Erdos674.solutionSet :=
  ErdosSwarm.Erdos674.example_mem
example : 2 ^ 12 * 3 ^ 6 = 2985984 ∧ 2 ^ 8 * 3 ^ 8 = 1679616 ∧ 2 ^ 11 * 3 ^ 7 = 4478976 := by
  norm_num
example : 12 * 2985984 + 8 * 1679616 = 11 * 4478976 ∧ 6 * 2985984 + 8 * 1679616 = 7 * 4478976 := by
  norm_num

-- Ko's family: `n = 2` is the example; `n = 3` gives `(2^70 7^14, 2^64 7^16, 2^68 7^15)`.
example : ErdosSwarm.Erdos674.ko 2 = (2 ^ 12 * 3 ^ 6, 2 ^ 8 * 3 ^ 8, 2 ^ 11 * 3 ^ 7) := by decide
example : ErdosSwarm.Erdos674.ko 3 = (2 ^ 70 * 7 ^ 14, 2 ^ 64 * 7 ^ 16, 2 ^ 68 * 7 ^ 15) := by
  decide
example : (2 ^ 70 * 7 ^ 14, 2 ^ 64 * 7 ^ 16, 2 ^ 68 * 7 ^ 15) ∈ Erdos674.solutionSet := by
  rw [show (2 ^ 70 * 7 ^ 14, 2 ^ 64 * 7 ^ 16, 2 ^ 68 * 7 ^ 15) = ErdosSwarm.Erdos674.ko 3 by
    decide]
  exact ErdosSwarm.Erdos674.ko_mem (by norm_num)

-- The general family and its growth.
example {n : ℕ} (hn : 2 ≤ n) : ErdosSwarm.Erdos674.ko n ∈ Erdos674.solutionSet :=
  ErdosSwarm.Erdos674.ko_mem hn
example {n : ℕ} (hn : 1 ≤ n) : n < (ErdosSwarm.Erdos674.ko n).2.2 :=
  ErdosSwarm.Erdos674.lt_ko_z hn
-- `n = 1` degenerates to `4^4 · 1^1 = 4^4` (here `y = 1`, so it is not in the set).
example : ErdosSwarm.Erdos674.ko 1 = (4, 1, 4) := by decide

#print axioms ErdosSwarm.Results.erdos_674
#print axioms ErdosSwarm.Results.erdos_674_variants_infinite
#print axioms ErdosSwarm.Erdos674.ko_identity
