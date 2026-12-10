import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos400.g_le` and `ErdosSwarm.Erdos400.upper_bound`

Restates `g_le` token for token, derives `0 < g 2 8 ≤ 8` from `g_le` and Formal Conjectures'
`erdos_400.variants.g_pos`, checks that `upper_bound` has the upstream statement, and pins the
axioms of both theorems.
-/

/-- The statement of `g_le` from the task, token for token. -/
example {k n : ℕ} (hn : 1 ≤ n) : Erdos400.g k n ≤ k * (Nat.log 2 n + 1) :=
  ErdosSwarm.Erdos400.g_le hn

/-- `⌊log₂ 8⌋ = 3`. -/
example : Nat.log 2 8 = 3 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

/-- `0 < g₂(8) ≤ 2 (⌊log₂ 8⌋ + 1) = 8`. -/
example : 0 < Erdos400.g 2 8 ∧ Erdos400.g 2 8 ≤ 8 := by
  refine ⟨Erdos400.erdos_400.variants.g_pos 2 8 le_rfl, ?_⟩
  have h := ErdosSwarm.Erdos400.g_le (k := 2) (n := 8) (by norm_num)
  rwa [Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num : 8 < 2 ^ 4)] at h

/-- `upper_bound` has the upstream statement. -/
example : type_of% @_root_.Erdos400.erdos_400.variants.upper_bound :=
  ErdosSwarm.Erdos400.upper_bound

/-- The upstream statement, token for token, at `k = 3`. -/
example : (fun n : ℕ ↦ (Erdos400.g 3 n : ℝ)) ≪ (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  ErdosSwarm.Erdos400.upper_bound 3 (by norm_num)

/--
info: 'ErdosSwarm.Erdos400.g_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos400.g_le

/--
info: 'ErdosSwarm.Erdos400.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos400.upper_bound
