import ErdosSwarm

/-!
# Fixture for Erdős #379

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also runs the
construction on small cases:
* the base-`3` carries of `32 + 32 = 64` (`64 = 2101₃`, `32 = 1012₃`) at positions `1, 2` give
  `9 ∣ C(64, 32)`, the one `k` where `C(64, k)` has `v₂ < 2`;
* `s = 2`, `q = 5`, `a = 20` (`2 ^ 20 ≡ 1 (mod 25)`) gives `2 ≤ S (2 ^ 20)`;
* `S n ≥ 3` for some `n ≥ 100`.
-/

open Finset

/-- The Results entry. -/
example : type_of% @_root_.Erdos379.erdos_379 :=
  ErdosSwarm.Results.erdos_379

-- The literal FC statement (FC 379.lean:45, `namespace Erdos379`, `open Filter`).

namespace Erdos379

open Filter

example : atTop.limsup (fun n => (S n : ℕ∞)) = ⊤ :=
  ErdosSwarm.Erdos379.erdos_379

example : atTop.limsup (fun n => (S n : ℕ∞)) = ⊤ :=
  ErdosSwarm.Results.erdos_379

end Erdos379

/-- Two base-`3` carries in `32 + 32 = 64` (`64 % 3 = 1 < 2 = 32 % 3`, `64 % 9 = 1 < 5 = 32 % 9`)
give `3 ^ 2 ∣ C(64, 32)`. -/
example : 3 ^ 2 ∣ Nat.choose 64 32 :=
  ErdosSwarm.Erdos379.pow_dvd_choose_of_carries (c := 1) Nat.prime_three (by norm_num) le_rfl
    (by decide)

/-- `C(64, 32)` has only one factor `2` (`v₂ = 6 − v₂(32) = 1`): the base-`2` carries alone do
not reach `s = 2` at `k = 32`, which is why the second prime is needed. -/
example : ¬ 2 ^ 2 ∣ Nat.choose 64 32 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- `2 ^ 20 ≡ 1 (mod 5 ^ 2)`, so `n = 2 ^ 20` works for `s = 2` with `q = 5 > 2 ^ 2`. -/
example : 2 ^ 20 ≡ 1 [MOD 5 ^ 2] := by decide

/-- Hence every `C(2 ^ 20, k)`, `1 ≤ k < 2 ^ 20`, is divisible by `2 ^ 2` or `5 ^ 2`, and
`2 ≤ S (2 ^ 20)`. -/
example : 2 ≤ Erdos379.S (2 ^ 20) :=
  ErdosSwarm.Erdos379.le_S (by norm_num) fun k hk =>
    ErdosSwarm.Erdos379.exists_pow_dvd_choose (q := 5) (by norm_num) (by norm_num)
      Nat.prime_five (by norm_num) (by decide) (mem_Ico.1 hk).1 (mem_Ico.1 hk).2

/-- Some `n ≥ 100` has `S n ≥ 3`. -/
example : ∃ n ≥ 100, 3 ≤ Erdos379.S n :=
  ErdosSwarm.Erdos379.exists_le_S 3 100

/-- info: 'ErdosSwarm.Erdos379.pow_dvd_choose_of_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos379.pow_dvd_choose_of_carries

/-- info: 'ErdosSwarm.Erdos379.exists_pow_dvd_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos379.exists_pow_dvd_choose

/-- info: 'ErdosSwarm.Erdos379.erdos_379' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos379.erdos_379

/-- info: 'ErdosSwarm.Results.erdos_379' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_379
