import ErdosSwarm

/-! # Checking Erdős Problem 477, `variants.degree_two_dvd_condition_b_ne_zero` -/

open Polynomial Set ErdosSwarm.Erdos477

/-- The FC statement, restated token for token, proved by the module theorem. -/
example {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  ErdosSwarm.Erdos477.degree_two_dvd_condition_b_ne_zero ha hb hab

/-- The same literal statement, proved by the Results export. -/
example {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  ErdosSwarm.Results.erdos_477_variants_degree_two_dvd_condition_b_ne_zero ha hb hab

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero :=
  ErdosSwarm.Erdos477.degree_two_dvd_condition_b_ne_zero
example : type_of% @_root_.Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero :=
  ErdosSwarm.Results.erdos_477_variants_degree_two_dvd_condition_b_ne_zero

/- ## The AlphaProof instance `X² - X + 1` (`a = 1`, `b = -1`, `c = 1`) -/

/-- The hypotheses hold for `a = 1`, `b = -1`, so the theorem covers `X² - X + 1`. -/
example : ∀ A : Set ℤ, ∃ z,
    ¬ ∃! p ∈ A ×ˢ Set.range ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval, z = p.1 + p.2 :=
  degree_two_dvd_condition_b_ne_zero (by norm_num) (by norm_num) (by norm_num)

/-- `eval_quad`: `X² - X + 1` takes the value `7` at `3` and `1` at both `0` and `1`. -/
example : ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval 3 = 7 := by
  rw [eval_quad]; norm_num
example : ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval 0 =
    ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval 1 := by
  rw [eval_quad, eval_quad]; norm_num

/-- `eval_quad_add_sub` with `b = a m`, `m = -1`: `f(k - 1) - f(k) = -2 (k - 1)`. -/
example (k : ℤ) : ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval (k + -1) -
    ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval k = 2 * (-1) * (k + -1) :=
  eval_quad_add_sub (by norm_num) k

/-- `eval_quad_add_sub` with `a = 2`, `m = 3`, `b = 6`: `f(k + 3) - f(k) = 12 (k + 3)`. -/
example (c k : ℤ) : ((2 : ℤ) • X ^ 2 + (6 : ℤ) • X + C c : ℤ[X]).eval (k + 3) -
    ((2 : ℤ) • X ^ 2 + (6 : ℤ) • X + C c : ℤ[X]).eval k = 2 * 6 * (k + 3) :=
  eval_quad_add_sub (by norm_num) k

/-- `eq_of_add_eval_eq`: `0 + f(2) = 2 + f(0) = 3` for `f = X² - X + 1`, so `{0, 2}` has no
unique representation (`0` and `2` differ by a multiple of `2 b = -2`). -/
example (h : ∀ z, ∃! p ∈ ({0, 2} : Set ℤ) ×ˢ
    Set.range ((1 : ℤ) • X ^ 2 + (-1 : ℤ) • X + C 1 : ℤ[X]).eval, z = p.1 + p.2) : False := by
  have := eq_of_add_eval_eq h (x := 0) (y := 2) (j := 2) (k := 0) (by simp) (by simp)
    (by rw [eval_quad, eval_quad]; norm_num)
  norm_num at this

/-- `finite_of_dvd_sub`: a set whose elements are distinct mod `5` is finite. -/
example (A : Set ℤ) (h : ∀ x ∈ A, ∀ y ∈ A, (5 : ℤ) ∣ y - x → x = y) : A.Finite :=
  finite_of_dvd_sub (by norm_num) h

/-- `finite_of_dvd_sub` needs `N ≠ 0`: with `N = 0` the hypothesis holds for all of `ℤ`. -/
example : ∀ x ∈ (univ : Set ℤ), ∀ y ∈ (univ : Set ℤ), (0 : ℤ) ∣ y - x → x = y := by
  intro x _ y _ h
  have := zero_dvd_iff.1 h
  omega
example : ¬ (univ : Set ℤ).Finite := Set.infinite_univ

/-- `not_uniqueRep_quad` with a negative leading coefficient: `-3 X² + 6 X` (`a = -3`, `b = 6`). -/
example (A : Set ℤ) : ¬ ∀ z, ∃! p ∈ A ×ˢ Set.range ((-3 : ℤ) • X ^ 2 + (6 : ℤ) • X + C 0 : ℤ[X]).eval,
    z = p.1 + p.2 :=
  not_uniqueRep_quad (by norm_num) (by norm_num) (by norm_num) A

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos477.degree_two_dvd_condition_b_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.degree_two_dvd_condition_b_ne_zero

/--
info: 'ErdosSwarm.Results.erdos_477_variants_degree_two_dvd_condition_b_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_477_variants_degree_two_dvd_condition_b_ne_zero

/--
info: 'ErdosSwarm.Erdos477.not_uniqueRep_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.not_uniqueRep_quad

/--
info: 'ErdosSwarm.Erdos477.finite_of_dvd_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.finite_of_dvd_sub

/--
info: 'ErdosSwarm.Erdos477.eq_of_add_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.eq_of_add_eval_eq

/--
info: 'ErdosSwarm.Erdos477.eval_quad_add_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.eval_quad_add_sub
