import ErdosSwarm

/-!
Fixture for Erdős #413, `variants.bigOmega_largest_barrier_lt_100k`: `99840` is the largest
`Ω`-barrier below `10 ^ 5` (`n` is a barrier if `m + Ω m ≤ n` for every `m < n`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ArithmeticFunction Erdos413
open scoped Omega

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k :=
  ErdosSwarm.Results.erdos_413_variants_bigOmega_largest_barrier_lt_100k

example : IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840 :=
  ErdosSwarm.Results.erdos_413_variants_bigOmega_largest_barrier_lt_100k

-- `99840` is a barrier, and `99841` is not: `99840 = 2 ^ 9 · 3 · 5 · 13` has `Ω = 12`.
example : IsBarrier (fun m => Ω m) 99840 :=
  ErdosSwarm.Results.erdos_413_variants_bigOmega_largest_barrier_lt_100k.1.2
example : Ω 99840 = 12 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
example : ¬ IsBarrier (fun m => Ω m) 99841 := fun h => by
  have h1 : ((99840 : ℕ) : ℝ) + (Ω 99840 : ℝ) ≤ ((99841 : ℕ) : ℝ) := h 99840 (by norm_num)
  rw [show Ω 99840 = 12 by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]] at h1
  norm_num at h1

-- the tightest `m` below the barrier: `99836 = 2 ^ 2 · 11 · 2269` and `99840 - 99836 = 4`
example : Ω 99836 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
example : 99836 + Ω 99836 = 99840 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
example : 99836 + Ω 99836 ≤ 99840 := ErdosSwarm.Erdos413.add_cardFactors_le (by norm_num)

-- the last witness: `99996 = 2 ^ 2 · 3 · 13 · 641` and `99996 + 5 > 99999`
example : ∃ m < 99999, 99999 < m + Ω m :=
  ErdosSwarm.Erdos413.exists_lt_add_cardFactors (by norm_num) (by norm_num)

-- `Ω m ≤ 16` below `2 ^ 17`
example : Ω 65536 = 16 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
example : Ω 131071 ≤ 16 := ErdosSwarm.Erdos413.cardFactors_le_sixteen (by norm_num)

/--
info: 'ErdosSwarm.Erdos413.bigOmega_largest_barrier_lt_100k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos413.bigOmega_largest_barrier_lt_100k

/--
info: 'ErdosSwarm.Results.erdos_413_variants_bigOmega_largest_barrier_lt_100k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_413_variants_bigOmega_largest_barrier_lt_100k
