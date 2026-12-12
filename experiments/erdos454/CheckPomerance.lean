import ErdosSwarm

/-!
Root-only fixture for Erdős #454 `variants.two_le_limsup` (`ErdosSwarm/Erdos454Pomerance.lean`).

* The FC statement (FC 454.lean:45-46), restated verbatim and proved from the module and from
  `Results`.
* An instance: `n = 3` is a strictly convex index (`p_2, …, p_5 = 5, 7, 11, 13`, and
  `2·7 < 11 + 5`, `2·7 < 13 + 3`), so `two_mul_add_two_le_f` gives `16 ≤ f 3`, i.e.
  `f 3 - 2 p_3 ≥ 2`.
-/

open Erdos454 Filter in
theorem check_two_le_limsup :
    2 ≤ limsup (fun n => (f n - 2 * n.nth Prime : ℕ∞)) atTop :=
  ErdosSwarm.Erdos454.two_le_limsup

theorem check_two_le_limsup_results : type_of% @Erdos454.erdos_454.variants.two_le_limsup :=
  ErdosSwarm.Results.erdos_454_variants_two_le_limsup

example : type_of% @Erdos454.erdos_454.variants.two_le_limsup := check_two_le_limsup

theorem two_mul_add_two_le_f_three : 2 * Nat.nth Nat.Prime 3 + 2 ≤ Erdos454.f 3 := by
  apply ErdosSwarm.Erdos454.two_mul_add_two_le_f (by norm_num)
  intro i hi hi3
  interval_cases i
  · simp [Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
      Nat.nth_prime_two_eq_five]
  · simp [Nat.nth_prime_three_eq_seven, Nat.nth_prime_one_eq_three]

/-- The instance in numbers: `2 p_3 + 2 = 16 ≤ f 3`. -/
example : 2 * Nat.nth Nat.Prime 3 + 2 = 16 ∧ 16 ≤ Erdos454.f 3 := by
  have h : 2 * Nat.nth Nat.Prime 3 + 2 = 16 := by rw [Nat.nth_prime_three_eq_seven]
  exact ⟨h, h ▸ two_mul_add_two_le_f_three⟩

example : ∃ᶠ n : ℕ in Filter.atTop, 2 * Nat.nth Nat.Prime n + 2 ≤ Erdos454.f n :=
  ErdosSwarm.Erdos454.frequently_two_mul_add_two_le_f

/--
info: 'ErdosSwarm.Erdos454.two_le_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos454.two_le_limsup

/--
info: 'ErdosSwarm.Results.erdos_454_variants_two_le_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_454_variants_two_le_limsup

/--
info: 'ErdosSwarm.Erdos454.exists_strict_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos454.exists_strict_convex
