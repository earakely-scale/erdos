import ErdosSwarm

/-! # Checking Erdős Problem 331 (Ruzsa's counterexample) -/

open Nat Filter
open scoped Asymptotics

namespace Erdos331

open scoped Classical in
/-- The FC statement, restated token for token, proved by the module theorem. -/
example :
    ¬ ∀ A B : Set ℕ,
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count (· ∈ A) n : ℝ)) →
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count (· ∈ B) n : ℝ)) →
    { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }.Infinite :=
  ErdosSwarm.Erdos331.erdos_331

open scoped Classical in
/-- The same literal statement, proved by the Results export. -/
example :
    ¬ ∀ A B : Set ℕ,
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count (· ∈ A) n : ℝ)) →
    (fun (n : ℕ) ↦ (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop] (fun (n : ℕ) ↦ (count (· ∈ B) n : ℝ)) →
    { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ A ∧ a₂ ∈ A ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ }.Infinite :=
  ErdosSwarm.Results.erdos_331

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos331.erdos_331 := ErdosSwarm.Erdos331.erdos_331
example : type_of% @_root_.Erdos331.erdos_331 := ErdosSwarm.Results.erdos_331

end Erdos331

open ErdosSwarm.Erdos331

/-- The two sets, as defined. -/
example (n : ℕ) : n ∈ EvenDigits ↔ ∀ j, n / 4 ^ j % 4 ≤ 1 := Iff.rfl
example (n : ℕ) : n ∈ OddDigits ↔ ∀ j, n / 4 ^ j % 4 = 0 ∨ n / 4 ^ j % 4 = 2 := Iff.rfl

theorem zero_mem_even : 0 ∈ EvenDigits := by simp [EvenDigits]
theorem zero_mem_odd : 0 ∈ OddDigits := by simp [OddDigits]

/-- `5 = 0b101 = (11)₄ ∈ A` and `10 = 0b1010 = (22)₄ ∈ B`. -/
example : 5 ∈ EvenDigits :=
  EvenDigits.four_mul_add (x := 1) (EvenDigits.four_mul_add (x := 0) zero_mem_even le_rfl) le_rfl
example : 10 ∈ OddDigits :=
  OddDigits.four_mul_add (x := 2) (OddDigits.four_mul_add (x := 0) zero_mem_odd (.inr rfl)) (.inr rfl)

/-- `2 = (2)₄ ∉ A` and `1 = (1)₄ ∉ B`. -/
example : 2 ∉ EvenDigits := fun h => absurd (EvenDigits.mod_four h) (by decide)
example : 1 ∉ OddDigits := fun h => by have := OddDigits.mod_four h; omega

/-- Unique representation, e.g. `15 = 5 + 10`: any `a + b = 15` with `a ∈ A`, `b ∈ B` has `a = 5`. -/
example (a b : ℕ) (ha : a ∈ EvenDigits) (hb : b ∈ OddDigits) (h : a + b = 15) : a = 5 :=
  unique_rep 15 a b 5 10 ha hb
    (EvenDigits.four_mul_add (x := 1) (EvenDigits.four_mul_add (x := 0) zero_mem_even le_rfl) le_rfl)
    (OddDigits.four_mul_add (x := 2) (OddDigits.four_mul_add (x := 0) zero_mem_odd (.inr rfl))
      (.inr rfl)) h rfl

open scoped Classical in
/-- Counts: at least `2 ^ m` elements below `4 ^ m`, e.g. `4` below `16`. -/
example : 4 ≤ count (· ∈ EvenDigits) 16 := pow_le_count_evenDigits 2
open scoped Classical in
example : 4 ≤ count (· ∈ OddDigits) 16 := pow_le_count_oddDigits 2

open scoped Classical in
/-- `√n ≤ 2 · count` at `n = 10`. -/
example : Real.sqrt 10 ≤ 2 * (count (· ∈ EvenDigits) 10 : ℝ) := by
  exact_mod_cast sqrt_le_two_mul_count (p := (· ∈ EvenDigits)) pow_le_count_evenDigits
    (n := 10) (by norm_num)

/-- The solution set is empty. -/
example : { s : ℕ × ℕ × ℕ × ℕ | let ⟨a₁, a₂, b₁, b₂⟩ := s
      a₁ ∈ EvenDigits ∧ a₂ ∈ EvenDigits ∧ b₁ ∈ OddDigits ∧ b₂ ∈ OddDigits ∧
      a₁ ≠ a₂ ∧ a₁ + b₂ = a₂ + b₁ } = ∅ := solutions_eq_empty

/-- info: 'ErdosSwarm.Erdos331.erdos_331' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.erdos_331

/-- info: 'ErdosSwarm.Results.erdos_331' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_331

/-- info: 'ErdosSwarm.Erdos331.unique_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.unique_rep

/-- info: 'ErdosSwarm.Erdos331.pow_le_count_evenDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.pow_le_count_evenDigits

/-- info: 'ErdosSwarm.Erdos331.pow_le_count_oddDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.pow_le_count_oddDigits

/-- info: 'ErdosSwarm.Erdos331.isBigO_evenDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.isBigO_evenDigits

/-- info: 'ErdosSwarm.Erdos331.isBigO_oddDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.isBigO_oddDigits

/-- info: 'ErdosSwarm.Erdos331.solutions_eq_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos331.solutions_eq_empty
