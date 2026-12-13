import ErdosSwarm

/-! # The length-ten witness for Erdős Problem 141, `first_cases`, and their axiom dependencies -/

open Erdos141 ErdosSwarm.Erdos141Ten

example :
    ({100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399, 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609} : Set ℕ).IsAPAndPrimeProgressionOfLength
      10 :=
  ten_consecutive

example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 10 := exists_ten

/-- FC's `first_cases`, verbatim through `type_of%`, from the module. -/
example : type_of% @Erdos141.erdos_141.variants.first_cases := first_cases

/-- The same statement from the `Results` export. -/
example : ∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k :=
  ErdosSwarm.Results.erdos_141_variants_first_cases

/-- The `type_of%` form from the `Results` export. -/
example : type_of% @Erdos141.erdos_141.variants.first_cases :=
  ErdosSwarm.Results.erdos_141_variants_first_cases

/-- Instances: lengths `3`, `8` and `10` (prefixes of the ten-term progression). -/
example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 3 := first_cases 3 le_rfl (by norm_num)
example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 8 := first_cases 8 (by norm_num) (by norm_num)
example : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 10 := first_cases 10 (by norm_num) le_rfl

/-- The prefix lemma at length `4`, with the explicit start and difference. -/
example : ({100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 + n • 210 | (n : ℕ) (_ : n < ((4 : ℕ) : ℕ∞))} : Set ℕ).IsAPAndPrimeProgressionOfLength 4 :=
  prefix_consecutive 4 (by norm_num)

/--
info: 'ErdosSwarm.Erdos141Ten.ten_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Ten.ten_consecutive

/--
info: 'ErdosSwarm.Erdos141Ten.first_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Ten.first_cases

/--
info: 'ErdosSwarm.Results.erdos_141_variants_first_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_141_variants_first_cases
