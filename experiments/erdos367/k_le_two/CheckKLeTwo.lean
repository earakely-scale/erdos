import ErdosSwarm

/-!
# Check: Erdős #367, `erdos_367.variants.k_le_two`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos367/k_le_two/CheckKLeTwo.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos367.erdos_367.variants.k_le_two :=
  ErdosSwarm.Results.erdos_367_variants_k_le_two

-- The same statement, written out token for token as in FC 367.lean:69.
section Literal

open Asymptotics Filter Erdos367

example : ∀ k : ℕ, k ≤ 2 →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) :=
  ErdosSwarm.Results.erdos_367_variants_k_le_two

end Literal

-- `B` unfolded.
example (r n : ℕ) : Erdos367.B r n =
    ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i := rfl

-- Values: `B₂(12) = 4`, `B₂(30) = 1`, `B₂(72) = 72`, `B₃(72) = 8`, `B₂(0) = 1`.
example : Erdos367.B 2 12 = 4 := by decide +kernel
example : Erdos367.B 2 30 = 1 := by decide +kernel
example : Erdos367.B 2 72 = 72 := by decide +kernel
example : Erdos367.B 3 72 = 8 := by decide +kernel
example : Erdos367.B 2 0 = 1 := ErdosSwarm.Erdos367.B_zero 2

-- The lemmas: `B r m ∣ m` (`m ≠ 0`), `B r m ≤ m + 1`, and the `k ≤ 2` product bounds.
example (r m : ℕ) (hm : m ≠ 0) : Erdos367.B r m ∣ m := ErdosSwarm.Erdos367.B_dvd r hm
example (r m : ℕ) : Erdos367.B r m ≤ m + 1 := ErdosSwarm.Erdos367.B_le_succ r m
example (r k n : ℕ) (hk : k ≤ 2) :
    ∏ m ∈ Finset.Ico n (n + k), Erdos367.B r m ≤ (n + 2) ^ 2 :=
  ErdosSwarm.Erdos367.prod_B_le hk n
example (r k n : ℕ) (hk : k ≤ 2) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ico n (n + k), Erdos367.B r m ≤ 9 * n ^ 2 :=
  ErdosSwarm.Erdos367.prod_B_le_nine_mul_sq hk hn

-- `n = 8, k = 2`: `B₂(8) B₂(9) = 8 · 9 = 72 ≤ 9 · 8²`.
example : ∏ m ∈ Finset.Ico 8 (8 + 2), Erdos367.B 2 m = 72 := by decide +kernel

#print axioms ErdosSwarm.Results.erdos_367_variants_k_le_two
#print axioms ErdosSwarm.Erdos367.prod_B_le_nine_mul_sq
