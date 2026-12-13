import ErdosSwarm

/-!
Fixture for Erdős #267, eventual doubling: if `1 ≤ n K₀` and `n_{k+1} ≥ 2 n_k` for every
`k ≥ K₀`, then `∑' k, 1 / F(n_k)` is irrational.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

-- the theorem, restated
example (n : ℕ → ℕ) (K₀ : ℕ) (h0 : 1 ≤ n K₀) (h2 : ∀ k ≥ K₀, 2 * n k ≤ n (k + 1)) :
    Irrational (∑' k, (1 : ℝ) / Nat.fib (n k)) :=
  ErdosSwarm.Erdos267.irrational_of_eventually_two_mul_le n K₀ h0 h2

-- an instance with `n 0 = 0`, where `irrational_of_two_mul_le` alone does not apply:
-- `n k = if k = 0 then 0 else 2^(k-1)` with `K₀ = 1`
example : Irrational (∑' k, (1 : ℝ) / Nat.fib (if k = 0 then 0 else 2 ^ (k - 1))) :=
  ErdosSwarm.Erdos267.irrational_of_eventually_two_mul_le
    (fun k => if k = 0 then 0 else 2 ^ (k - 1)) 1 (by simp) (fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      show 2 * (if 1 + j = 0 then 0 else 2 ^ (1 + j - 1)) ≤
        (if 1 + j + 1 = 0 then 0 else 2 ^ (1 + j + 1 - 1))
      rw [if_neg (by omega), if_neg (by omega), show 1 + j - 1 = j by omega,
        show 1 + j + 1 - 1 = j + 1 by omega, pow_succ]
      omega)

-- the hypothesis `1 ≤ n 0` of `irrational_of_two_mul_le` fails for that sequence
example : ¬ 1 ≤ (fun k : ℕ => if k = 0 then 0 else 2 ^ (k - 1)) 0 := by simp

/--
info: 'ErdosSwarm.Erdos267.irrational_of_eventually_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos267.irrational_of_eventually_two_mul_le
