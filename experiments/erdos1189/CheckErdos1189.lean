import ErdosSwarm

/-! # Checking Erdős Problem 1189, `variants.sun` and `parts.iv` -/

open Filter Asymptotics

namespace Erdos1189

/-- The FC statement `variants.sun`, restated token for token, proved by the module theorem. -/
example (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) :=
  ErdosSwarm.Erdos1189.sun p hp hodd

/-- The same literal statement, proved by the Results export. -/
example (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) :=
  ErdosSwarm.Results.erdos_1189_variants_sun p hp hodd

/-- The FC statement `parts.iv`, restated token for token, proved by the module theorem. -/
example :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite :=
  ErdosSwarm.Erdos1189.parts_iv

/-- The same literal statement, proved by the Results export. -/
example :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite :=
  ErdosSwarm.Results.erdos_1189_parts_iv

end Erdos1189

/-- All four exports have the FC types. -/
example : type_of% @_root_.Erdos1189.erdos_1189.variants.sun := ErdosSwarm.Erdos1189.sun
example : type_of% @_root_.Erdos1189.erdos_1189.variants.sun :=
  ErdosSwarm.Results.erdos_1189_variants_sun
example : type_of% @_root_.Erdos1189.erdos_1189.parts.iv := ErdosSwarm.Erdos1189.parts_iv
example : type_of% @_root_.Erdos1189.erdos_1189.parts.iv := ErdosSwarm.Results.erdos_1189_parts_iv

open ErdosSwarm.Erdos1189 Erdos1189 Finset

/- ## `p = 3`: the divisors of `12`, Erdős's example -/

/-- The moduli for `p = 3` are `2, 3, 4, 6, 12`. -/
example : sunSet 3 = {2, 3, 4, 6, 12} := by decide

/-- `sun` at `p = 3`: the divisors `> 1` of `12` form an irreducible covering set. -/
example : IsIrreducibleCoveringSet ((12 : ℕ).divisors.filter (1 < ·)) :=
  sun 3 Nat.prime_three ⟨1, rfl⟩

/-- `12` and `80 = 2⁴ · 5` lie in the `parts.iv` set. -/
example : 12 ∈ {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))} :=
  sun 3 Nat.prime_three ⟨1, rfl⟩
example : 80 ∈ {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))} :=
  sun 5 (by norm_num) ⟨2, rfl⟩

/-- Dropping `12` leaves no covering set, whatever the residues. -/
example : ¬ IsCoveringSet {2, 3, 4, 6} :=
  not_isCoveringSet_of_ssubset Nat.prime_three ⟨1, rfl⟩ (by decide)

/-- Dropping `2` leaves no covering set either. -/
example : ¬ IsCoveringSet {3, 4, 6, 12} :=
  not_isCoveringSet_of_ssubset Nat.prime_three ⟨1, rfl⟩ (by decide)

/- ## The pieces at `p = 5` (moduli `2, 4, 8, 16, 5, 10, 20, 40, 80`) -/

/-- `mem_sunSet`: `16 = 2⁴` and `80 = 2⁴ · 5` are moduli, `32` and `1` are not. -/
example : 16 ∈ sunSet 5 := (mem_sunSet (by norm_num) ⟨2, rfl⟩).2 (Or.inl ⟨4, by norm_num⟩)
example : 80 ∈ sunSet 5 := (mem_sunSet (by norm_num) ⟨2, rfl⟩).2 (Or.inr ⟨4, by norm_num⟩)
example : 32 ∉ sunSet 5 := by decide
example : 1 ∉ sunSet 5 := by decide

/-- `not_dvd_two_pow`: `5 ∤ 2³`. -/
example : ¬ 5 ∣ 2 ^ 3 := not_dvd_two_pow (by norm_num) ⟨2, rfl⟩ 3

/-- `card_filter_le` is tight: with `r = 1`, `a = 3`, `m = 4`, exactly the four `t < 16` with
`t ≡ 2 (mod 4)` have `1 + 5 t ≡ 3 (mod 4)`, and the bound is `2 ^ (4 - 2) = 4`. -/
example : ((range (2 ^ (5 - 1))).filter
    (fun t : ℕ => ((1 : ℕ) + (5 : ℕ) * (t : ℤ)) ≡ 3 [ZMOD ((4 : ℕ) : ℤ)])) = {2, 6, 10, 14} := by
  decide
example : ((range (2 ^ (5 - 1))).filter
    (fun t : ℕ => ((1 : ℕ) + (5 : ℕ) * (t : ℤ)) ≡ 3 [ZMOD ((4 : ℕ) : ℤ)])).card ≤ 2 ^ (5 - 1 - 2) :=
  card_filter_le (by norm_num) ⟨2, rfl⟩ (by norm_num) (by norm_num) 1 3

/-- `filter_eq_empty`: modulus `2² · 5 = 20` with residue `7 ≢ 1 (mod 5)` covers no `1 + 5 t`. -/
example : ((range 16).filter
    (fun t : ℕ => ((1 : ℕ) + (5 : ℕ) * (t : ℤ)) ≡ 7 [ZMOD ((2 ^ 2 * 5 : ℕ) : ℤ)])) = ∅ :=
  filter_eq_empty 2 1 7 (by decide) 16

/-- `geom_sum_Icc` at `n = 4`: `8 + 4 + 2 + 1 + 1 = 16`. -/
example : ∑ i ∈ Icc 1 4, 2 ^ (4 - i) + 1 = 2 ^ 4 := geom_sum_Icc 4

/- ## `Odd p` is needed: for `p = 2` the divisors `> 1` of `2 ^ 1 * 2 = 4` do not cover -/

example : ¬ IsCoveringSet ((2 ^ (2 - 1) * 2).divisors.filter (1 < ·)) := by
  rintro ⟨-, a, ha⟩
  have hs : (2 ^ (2 - 1) * 2).divisors.filter (1 < ·) = {2, 4} := by decide
  rw [hs] at ha
  by_cases h : (a 2 + 1) ≡ a 4 [ZMOD 4]
  · obtain ⟨m, hm, hz⟩ := ha (a 2 + 3)
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp only [Int.ModEq] at h hz <;> push_cast at hz <;> omega
  · obtain ⟨m, hm, hz⟩ := ha (a 2 + 1)
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp only [Int.ModEq] at h hz <;> push_cast at hz <;> omega

/-- info: 'ErdosSwarm.Erdos1189.sun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.sun
/-- info: 'ErdosSwarm.Erdos1189.parts_iv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.parts_iv
/--
info: 'ErdosSwarm.Results.erdos_1189_variants_sun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_1189_variants_sun
/--
info: 'ErdosSwarm.Results.erdos_1189_parts_iv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_1189_parts_iv
/--
info: 'ErdosSwarm.Erdos1189.subset_of_isCoveringSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.subset_of_isCoveringSet
/--
info: 'ErdosSwarm.Erdos1189.isCoveringSet_sunSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos1189.isCoveringSet_sunSet
