import ErdosSwarm

/-! # Root-import checks for the elementary good and bad pairs in Erdős problem 349 -/

open ErdosSwarm.Results

/- The seven exports have exactly the pinned FC types. -/

example : type_of% @_root_.Erdos349.one_two_isGoodPair := erdos_349_one_two_isGoodPair
example : type_of% @_root_.Erdos349.dyadic_two_isGoodPair := erdos_349_dyadic_two_isGoodPair
example : type_of% @_root_.Erdos349.alpha_le_one_not_isGoodPair :=
  erdos_349_alpha_le_one_not_isGoodPair
example : type_of% @_root_.Erdos349.int_coeff_ge_two_not_isGoodPair :=
  erdos_349_int_coeff_ge_two_not_isGoodPair
example : type_of% @_root_.Erdos349.three_halves_two_not_isGoodPair :=
  erdos_349_three_halves_two_not_isGoodPair
example : type_of% @_root_.Erdos349.alpha_gt_two_not_isGoodPair :=
  erdos_349_alpha_gt_two_not_isGoodPair
example : type_of% @_root_.Erdos349.integer_isGoodPair_iff := erdos_349_integer_isGoodPair_iff

/- The same statements with the FC binders written out. -/

open Erdos349 in
example : IsGoodPair 1 2 := erdos_349_one_two_isGoodPair

open Erdos349 in
example (k : ℕ) : IsGoodPair (1 / 2 ^ k) 2 := erdos_349_dyadic_two_isGoodPair k

open Erdos349 in
example (t α : ℝ) (ht : 0 < t) (hα0 : 0 < α) (hα1 : α ≤ 1) : ¬ IsGoodPair t α :=
  erdos_349_alpha_le_one_not_isGoodPair t α ht hα0 hα1

open Erdos349 in
example (t : ℤ) (ht : 2 ≤ t) (α : ℤ) : ¬ IsGoodPair (t : ℝ) (α : ℝ) :=
  erdos_349_int_coeff_ge_two_not_isGoodPair t ht α

open Erdos349 in
example : ¬ IsGoodPair (3 / 2) 2 := erdos_349_three_halves_two_not_isGoodPair

open Erdos349 in
example (t α : ℝ) (ht : 0 < t) (hα : 2 < α) : ¬ IsGoodPair t α :=
  erdos_349_alpha_gt_two_not_isGoodPair t α ht hα

open Erdos349 in
example (t α : ℤ) (ht : 1 ≤ t) (hα : 1 ≤ α) :
    IsGoodPair (t : ℝ) (α : ℝ) ↔ t = 1 ∧ α = 2 :=
  erdos_349_integer_isGoodPair_iff t α ht hα

/- Instances. -/

open Erdos349 in
/-- `⌊2^n / 4⌋ = 0, 0, 1, 2, 4, …` is complete. -/
example : IsGoodPair (1 / 4) 2 := by
  convert erdos_349_dyadic_two_isGoodPair 2 using 1
  norm_num

open Erdos349 in
/-- `⌊5 · (1/2)^n⌋ = 5, 2, 1, 0, …` is bounded, so it is not complete. -/
example : ¬ IsGoodPair 5 (1 / 2) :=
  erdos_349_alpha_le_one_not_isGoodPair 5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

open Erdos349 in
/-- `⌊3 · 2^n⌋ = 3 · 2^n`: every subset sum is a multiple of `3`. -/
example : ¬ IsGoodPair 3 2 := by
  exact_mod_cast erdos_349_int_coeff_ge_two_not_isGoodPair 3 (by norm_num) 2

open Erdos349 in
/-- `⌊(1/2) · (5/2)^n⌋`: here `α = 5/2 > 2` with a non-integer coefficient. -/
example : ¬ IsGoodPair (1 / 2) (5 / 2) :=
  erdos_349_alpha_gt_two_not_isGoodPair (1 / 2) (5 / 2) (by norm_num) (by norm_num)

open Erdos349 in
/-- Among integer pairs, `(1, 3)` and `(2, 2)` are bad, `(1, 2)` is good. -/
example : ¬ IsGoodPair 1 3 ∧ ¬ IsGoodPair 2 2 ∧ IsGoodPair 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (erdos_349_integer_isGoodPair_iff 1 3 le_rfl (by norm_num)).not.2 (by norm_num)
    exact_mod_cast h
  · have h := (erdos_349_integer_isGoodPair_iff 2 2 (by norm_num) (by norm_num)).not.2
      (by norm_num)
    exact_mod_cast h
  · have h := (erdos_349_integer_isGoodPair_iff 1 2 le_rfl (by norm_num)).2 ⟨rfl, rfl⟩
    exact_mod_cast h

#print axioms ErdosSwarm.Results.erdos_349_one_two_isGoodPair
#print axioms ErdosSwarm.Results.erdos_349_dyadic_two_isGoodPair
#print axioms ErdosSwarm.Results.erdos_349_alpha_le_one_not_isGoodPair
#print axioms ErdosSwarm.Results.erdos_349_int_coeff_ge_two_not_isGoodPair
#print axioms ErdosSwarm.Results.erdos_349_three_halves_two_not_isGoodPair
#print axioms ErdosSwarm.Results.erdos_349_alpha_gt_two_not_isGoodPair
#print axioms ErdosSwarm.Results.erdos_349_integer_isGoodPair_iff
