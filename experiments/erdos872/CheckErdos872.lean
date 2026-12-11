import ErdosSwarm

/-!
# Fixture for Erdős #872 `variants.prime_question`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks the
argument on `n = 10`. The primes `{2, 3, 5, 7}` form a maximal primitive subset of `{2, …, 10}` of
size `π(10) = 4`, so the bound is attained, while `{4, 5, 6, 7, 9}` is a larger maximal one. The
top prime powers are `topPow 2 10 = 8`, `topPow 3 10 = 9`, `topPow 5 10 = 5` and
`topPow 7 10 = 7`, each with `10 < Q · Q`. Using top powers matters: `6` is comparable with both
primes `2` and `3`, but with neither `8` nor `9`, and `not_comparable_two` rules out every `a` with
`2 ≤ a ≤ 10` for that pair (`1` divides both).
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos872.erdos_872.variants.prime_question :=
  ErdosSwarm.Results.erdos_872_variants_prime_question

-- The literal FC statement (FC 872.lean:208-210, `namespace Erdos872`, `open Filter`).

open Filter

namespace Erdos872

example :
    ∀ n ≥ 2, ∀ A : Finset ℕ, Maximal (IsPrimitive n) A →
      ((Finset.Icc 2 n).filter Nat.Prime).card ≤ A.card :=
  ErdosSwarm.Erdos872.prime_question

example :
    ∀ n ≥ 2, ∀ A : Finset ℕ, Maximal (IsPrimitive n) A →
      ((Finset.Icc 2 n).filter Nat.Prime).card ≤ A.card :=
  ErdosSwarm.Results.erdos_872_variants_prime_question

end Erdos872

namespace Erdos872Fixture

open ErdosSwarm.Erdos872

/-- `π(10) = 4`: the primes in `{2, …, 10}` are `2, 3, 5, 7`. -/
example : (Finset.Icc 2 10).filter Nat.Prime = {2, 3, 5, 7} := by decide

/-- The primes `{2, 3, 5, 7}` are a maximal primitive subset of `{2, …, 10}`: each of
`4, 6, 8, 9, 10` is a multiple of `2` or `3`. -/
theorem primes_maximal : Maximal (Erdos872.IsPrimitive 10) {2, 3, 5, 7} := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro B hB hAB x hx
  have h2 : 2 ∈ B := hAB (by decide)
  have h3 : 3 ∈ B := hAB (by decide)
  have hx' := Finset.mem_Icc.1 (hB.1 hx)
  have hp := hB.2
  obtain ⟨hlo, hhi⟩ := hx'
  interval_cases x
  all_goals first
    | decide
    | exact absurd (by decide) (hp 2 h2 _ hx (by decide))
    | exact absurd (by decide) (hp 3 h3 _ hx (by decide))

/-- The bound is attained at `n = 10`. -/
example : ((Finset.Icc 2 10).filter Nat.Prime).card = ({2, 3, 5, 7} : Finset ℕ).card := by decide

/-- A larger maximal primitive subset of `{2, …, 10}`: `2 ∣ 4`, `3 ∣ 6`, `4 ∣ 8` and `5 ∣ 10`
block every other element. -/
theorem five_maximal : Maximal (Erdos872.IsPrimitive 10) {4, 5, 6, 7, 9} := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro B hB hAB x hx
  have h4 : 4 ∈ B := hAB (by decide)
  have h5 : 5 ∈ B := hAB (by decide)
  have h6 : 6 ∈ B := hAB (by decide)
  have hx' := Finset.mem_Icc.1 (hB.1 hx)
  have hp := hB.2
  obtain ⟨hlo, hhi⟩ := hx'
  interval_cases x
  all_goals first
    | decide
    | exact absurd (by decide) (hp _ hx 4 h4 (by decide))
    | exact absurd (by decide) (hp _ hx 6 h6 (by decide))
    | exact absurd (by decide) (hp 4 h4 _ hx (by decide))
    | exact absurd (by decide) (hp 5 h5 _ hx (by decide))

/-- The theorem applied to the larger set: `4 ≤ 5`. -/
example : ((Finset.Icc 2 10).filter Nat.Prime).card ≤ ({4, 5, 6, 7, 9} : Finset ℕ).card :=
  ErdosSwarm.Erdos872.prime_question 10 (by norm_num) _ five_maximal

/-- The top prime powers at `n = 10`. -/
example : topPow 2 10 = 8 ∧ topPow 3 10 = 9 ∧ topPow 5 10 = 5 ∧ topPow 7 10 = 7 := by
  simp only [topPow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show Nat.log 2 10 = 3 from by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num]; norm_num
  · rw [show Nat.log 3 10 = 2 from by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num]; norm_num
  · rw [show Nat.log 5 10 = 1 from by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num]; norm_num
  · rw [show Nat.log 7 10 = 1 from by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num]; norm_num

/-- `lt_topPow_mul_self` at `q = 2`, `n = 10`. -/
example : 10 < topPow 2 10 * topPow 2 10 := lt_topPow_mul_self Nat.prime_two (by norm_num)

/-- With primes instead of top powers, `6` is comparable with both `2` and `3`. -/
example : Comparable 6 2 ∧ Comparable 6 3 := ⟨Or.inr (by decide), Or.inr (by decide)⟩

/-- No `a` with `2 ≤ a ≤ 10` is comparable with both top powers `topPow 2 10` and
`topPow 3 10`. -/
example (a : ℕ) (ha2 : 2 ≤ a) (ha : a ≤ 10) :
    ¬ (Comparable a (topPow 2 10) ∧ Comparable a (topPow 3 10)) := fun h =>
  not_comparable_two Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
    ha2 ha h.1 h.2

end Erdos872Fixture

/-- info: 'ErdosSwarm.Erdos872.not_comparable_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos872.not_comparable_two

/-- info: 'ErdosSwarm.Erdos872.prime_question' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos872.prime_question

/-- info: 'ErdosSwarm.Results.erdos_872_variants_prime_question' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_872_variants_prime_question
