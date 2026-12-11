import ErdosSwarm

/-! # Checking Erdős Problem 423 (`variants.infinite_complement` and `variants.unbounded`)

The Hofstadter sequence `1, 2, 3, 5, 6, 8, 10, 11, 14, …` misses `4, 7, 9, 12, 13, 15, …`.
Bolan and Tang proved that it misses infinitely many integers, equivalently `a n - n → ∞`.
-/

open Filter

namespace Erdos423

/-- FC 423.lean:158-159, restated token for token, proved by the module theorem. -/
example :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a → Set.Infinite (Set.range a)ᶜ :=
  ErdosSwarm.Erdos423.infinite_complement

/-- The same literal statement, proved by the Results export. -/
example :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a → Set.Infinite (Set.range a)ᶜ :=
  ErdosSwarm.Results.erdos_423_variants_infinite_complement

/-- FC 423.lean:148-150, restated token for token, proved by the module theorem. -/
example :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ M : ℕ, ∀ᶠ n in atTop, M + n ≤ a n :=
  ErdosSwarm.Erdos423.unbounded

/-- The same literal statement, proved by the Results export. -/
example :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ M : ℕ, ∀ᶠ n in atTop, M + n ≤ a n :=
  ErdosSwarm.Results.erdos_423_variants_unbounded

end Erdos423

/-- All four exports have the FC types. -/
example : type_of% @_root_.Erdos423.erdos_423.variants.infinite_complement :=
  ErdosSwarm.Erdos423.infinite_complement
example : type_of% @_root_.Erdos423.erdos_423.variants.infinite_complement :=
  ErdosSwarm.Results.erdos_423_variants_infinite_complement
example : type_of% @_root_.Erdos423.erdos_423.variants.unbounded :=
  ErdosSwarm.Erdos423.unbounded
example : type_of% @_root_.Erdos423.erdos_423.variants.unbounded :=
  ErdosSwarm.Results.erdos_423_variants_unbounded

open ErdosSwarm.Erdos423

/-- A use of the result: eventually `a n ≥ n + 10`. -/
example (a : ℕ → ℕ) (ha : Erdos423.IsHofstadterSeq a) : ∀ᶠ n in atTop, 10 + n ≤ a n :=
  unbounded a ha 10

/- ## Runs of consecutive integers -/

/-- Gauss's sum at `A = 3`, `X = 4`: `(3 + 4 + 5 + 6) · 2 + 4 = 4 · (2 · 3 + 4) = 40`. -/
example : (∑ x ∈ Finset.range 4, (3 + x)) * 2 + 4 = 4 * (2 * 3 + 4) :=
  sum_range_add_mul_two 3 4

/-- The same value, checked independently. -/
example : (∑ x ∈ Finset.range 4, (3 + x)) * 2 + 4 = 40 := by decide

/-- `7 + 8 = 15` is not `16 = 2 ^ 4`. -/
example : ∑ x ∈ Finset.range 2, (7 + x) ≠ 2 ^ 4 :=
  sum_range_add_ne_two_pow 7 2 4 (by norm_num) le_rfl

/-- `c ≥ 1` is needed: `0 + 1 = 2 ^ 0`. -/
example : ∑ x ∈ Finset.range 2, (0 + x) = 2 ^ 0 := by decide

/-- `L ≥ 2` is needed: the one-term run `4` is `2 ^ 2`. -/
example : ∑ x ∈ Finset.range 1, (4 + x) = 2 ^ 2 := by decide

/- ## The mixed case -/

/-- At `A = 3`, `X = 2`, `S = 1`, `v = 1`: `m = 1 + 3 + 4 = 8 = 2 ^ (2v + 1)`, so `8m = P²`
with `P = 2 ^ (v + 2) = 8`, and `Y = 2X + 2A - 1 = 9` gives `Y² - P² = 17 = (2A - 1)² - 8S`. -/
example : ((2 * 2 + 2 * 3 - 1 : ℤ)) ^ 2 - ((2 : ℤ) ^ (1 + 2)) ^ 2 = (2 * 3 - 1 : ℤ) ^ 2 - 8 * 1 := by
  norm_num

/-- `le_of_sq_sub_sq` on that instance: `P = 8 ≤ 4A² + 8B` with `B = 1`, so `P` is still small. -/
example : (2 : ℤ) ^ (1 + 2) ≤ 4 * (3 : ℕ) ^ 2 + 8 * (1 : ℕ) :=
  le_of_sq_sub_sq 3 1 1 2 1 (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- In the proof `P = 2 ^ (v + 2)` exceeds `4A² + 8B`, and `8 · 2 ^ (2v + 1) = P²` (here `v = 3`). -/
example : 8 * 2 ^ (2 * 3 + 1) = (2 ^ (3 + 2)) ^ 2 := by norm_num

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos423.infinite_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos423.infinite_complement

/--
info: 'ErdosSwarm.Erdos423.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos423.unbounded

/--
info: 'ErdosSwarm.Results.erdos_423_variants_infinite_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_423_variants_infinite_complement

/--
info: 'ErdosSwarm.Results.erdos_423_variants_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_423_variants_unbounded

/--
info: 'ErdosSwarm.Erdos423.sum_range_add_ne_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos423.sum_range_add_ne_two_pow

/--
info: 'ErdosSwarm.Erdos423.le_of_sq_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos423.le_of_sq_sub_sq

/--
info: 'ErdosSwarm.Erdos423.step_of_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos423.step_of_bdd
