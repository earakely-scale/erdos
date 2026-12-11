import ErdosSwarm

/-! # Checking Erdős Problem 678: finitely many pairs at each `k` -/

open Asymptotics Filter Finset

/-- The FC statement (FC 678.lean:107-108), restated token for token, proved by the module
theorem. -/
example :
    ¬ ∀ᶠ k in atTop, {(m, n) | n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k}.Infinite :=
  ErdosSwarm.Erdos678.not_infinitely_many_pairs

/-- The same literal statement, proved by the Results export. -/
example :
    ¬ ∀ᶠ k in atTop, {(m, n) | n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k}.Infinite :=
  ErdosSwarm.Results.erdos_678_variants_not_infinitely_many_pairs

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos678.erdos_678.variants.not_infinitely_many_pairs :=
  ErdosSwarm.Erdos678.not_infinitely_many_pairs
example : type_of% @_root_.Erdos678.erdos_678.variants.not_infinitely_many_pairs :=
  ErdosSwarm.Results.erdos_678_variants_not_infinitely_many_pairs

open ErdosSwarm.Erdos678

/- ## The pairs at `k = 7` are nonempty and finite -/

/-- The referee's example `M(104, 8) < M(96, 7)` and Cambie's `M(62, 8) < M(52, 7)` are pairs
at `k = 7`, so `pairs 7` is the FC set at `k = 7` and it is nonempty. -/
example : (104, 96) ∈ pairs 7 ∧ (62, 52) ∈ pairs 7 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;> decide

/-- `pairs k` is literally the FC set. -/
example (k : ℕ) :
    pairs k = {(m, n) | n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k} := rfl

/-- At `k = 7` it is finite, and every pair has `n ≤ m < C 8`. -/
example : (pairs 7).Finite := pairs_finite 7
example : (104, 96) ∈ (Set.Iio (C 8)) ×ˢ (Set.Iio (C 8)) :=
  pairs_subset 7 ⟨by norm_num, by decide⟩

/-- `C 8 = 1 · 1 · 2² · 3³ · 4⁴ · 5⁵ · 6⁶ · 7⁷`. -/
example : C 8 = 1 * 1 * 2 ^ 2 * 3 ^ 3 * 4 ^ 4 * 5 ^ 5 * 6 ^ 6 * 7 ^ 7 := by
  simp [C, prod_range_succ]

/- ## The two bounds at small cases -/

/-- `M(96, 7) ≤ 103^7`. -/
example : lcmInterval 96 7 ≤ (96 + 7) ^ 7 := lcmInterval_le 96 7

/-- `(104 + 1)^8 ≤ M(104, 8) · C 8`. -/
example : (104 + 1) ^ 8 ≤ lcmInterval 104 8 * C 8 := pow_le_lcmInterval_mul 104 8

/-- The induction step at `m = 5`, `j = 3`: `M(5, 3) = lcm(6, 7, 8) = 168`, `M(5, 4) = 504`,
`gcd(9, 168) = 3 ≤ 3³`, and `9 · 168 = 504 · 3`. -/
example : lcmInterval 5 3 = 168 ∧ lcmInterval 5 4 = 504 ∧ Nat.gcd 9 168 = 3 ∧
    9 * 168 = 504 * 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
example : Nat.gcd (5 + 3 + 1) (lcmInterval 5 3) ≤ 3 ^ 3 := gcd_lcmInterval_le 5 3

/-- `∏_{x ∈ (5, 8]} x = 336 ≤ M(5, 3) · C 3 = 168 · 4`. -/
example : ∏ x ∈ Ioc 5 (5 + 3), x ≤ lcmInterval 5 3 * C 3 := prod_le_lcmInterval_mul 5 3
example : ∏ x ∈ Ioc 5 (5 + 3), x = 336 ∧ C 3 = 4 := by
  refine ⟨by decide, by simp [C, prod_range_succ]⟩

/-- `gcd(a, ∏ s) ∣ ∏ gcd(a, x)` at `a = 12`, `s = {2, 3, 4}`. -/
example : Nat.gcd 12 (∏ x ∈ ({2, 3, 4} : Finset ℕ), x) ∣ ∏ x ∈ ({2, 3, 4} : Finset ℕ),
    Nat.gcd 12 x := gcd_prod_dvd 12 _

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos678.not_infinitely_many_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos678.not_infinitely_many_pairs

/--
info: 'ErdosSwarm.Results.erdos_678_variants_not_infinitely_many_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_678_variants_not_infinitely_many_pairs

/--
info: 'ErdosSwarm.Erdos678.pairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos678.pairs_finite

/--
info: 'ErdosSwarm.Erdos678.prod_le_lcmInterval_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos678.prod_le_lcmInterval_mul

/--
info: 'ErdosSwarm.Erdos678.gcd_lcmInterval_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos678.gcd_lcmInterval_le

/--
info: 'ErdosSwarm.Erdos678.lcmInterval_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos678.lcmInterval_le
