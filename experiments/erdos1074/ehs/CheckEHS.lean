import ErdosSwarm

/-! Check the #1074 results: the Wilson split, the core step at `k = 7` (`7! + 1 = 71²`),
the FC statements `EHSNumbers_infinite` and `PillaiPrimes_infinite` (verbatim and via
`type_of%`), and the axioms. -/

open scoped Nat
open ErdosSwarm.Erdos1074

-- The Wilson split at `p = 23`, `k = 4`, `m = 18`: `4! · 18! ≡ (-1)^19 (mod 23)`.
example : ((4 ! : ℕ) : ZMod 23) * ((18 ! : ℕ) : ZMod 23) = (-1) ^ (18 + 1) :=
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  factorial_mul_factorial_eq 18 4 rfl

-- Chowla's example: `23 ∣ 18! + 1` and `23 ≢ 1 (mod 18)`, so `18` is an EHS number.
example : 18 ∈ Erdos1074.EHSNumbers := ⟨by norm_num, 23, by norm_num, by decide, by decide +kernel⟩

-- The core step at `k = 7` (odd, `15` composite): `7! + 1 = 5041 = 71²`, `m = 63`.
-- `71 ≡ 1 (mod 7)`, so the witness is `m = 63`: `71 ≢ 1 (mod 63)` and `71 ∣ 63! + 1`.
example : 7 ! + 1 = 71 ^ 2 := by decide
example : ∃ n, 1 ≤ n ∧ ¬ 71 ≡ 1 [MOD n] ∧ 71 ∣ n ! + 1 :=
  exists_of_dvd_factorial_add_one (by norm_num) ⟨3, rfl⟩ (by norm_num) (by decide)
example : ¬ 71 ≡ 1 [MOD 63] ∧ 71 ∣ 63 ! + 1 := by
  constructor
  · decide
  · decide +kernel

-- The FC statements, verbatim and via `type_of%`.
example : Erdos1074.EHSNumbers.Infinite := ehsNumbers_infinite
example : Erdos1074.PillaiPrimes.Infinite := pillaiPrimes_infinite
example : type_of% @_root_.Erdos1074.erdos_1074.variants.EHSNumbers_infinite :=
  ErdosSwarm.Results.erdos_1074_variants_EHSNumbers_infinite
example : type_of% @_root_.Erdos1074.erdos_1074.variants.PillaiPrimes_infinite :=
  ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_infinite

/-- info: 'ErdosSwarm.Erdos1074.ehsNumbers_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ehsNumbers_infinite

/-- info: 'ErdosSwarm.Erdos1074.pillaiPrimes_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pillaiPrimes_infinite

/-- info: 'ErdosSwarm.Results.erdos_1074_variants_EHSNumbers_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1074_variants_EHSNumbers_infinite

/--
info: 'ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1074_variants_PillaiPrimes_infinite
