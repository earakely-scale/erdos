import ErdosSwarm

/-! # Checking Erdős Problem 397 (equal products of central binomial coefficients) -/

open Nat

/-- The FC statement (FC 397.lean:55-57), restated token for token, proved by the module
theorem. -/
example :
    ¬ {(M, N) : Finset ℕ × Finset ℕ | Disjoint M N ∧
    ∏ i ∈ M, centralBinom i = ∏ j ∈ N, centralBinom j}.Finite :=
  ErdosSwarm.Erdos397.erdos_397

/-- The same literal statement, proved by the Results export. -/
example :
    ¬ {(M, N) : Finset ℕ × Finset ℕ | Disjoint M N ∧
    ∏ i ∈ M, centralBinom i = ∏ j ∈ N, centralBinom j}.Finite :=
  ErdosSwarm.Results.erdos_397

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos397.erdos_397 := ErdosSwarm.Erdos397.erdos_397
example : type_of% @_root_.Erdos397.erdos_397 := ErdosSwarm.Results.erdos_397

open ErdosSwarm.Erdos397

/- ## The family at `a = 2` -/

/-- At `a = 2`: `c = 49`, `M = {2, 6, 49}`, `N = {3, 4, 50}`. -/
example : c 2 = 49 := rfl
example : M 2 = {2, 6, 49} := rfl
example : N 2 = {3, 4, 50} := rfl

/-- The two factorisations behind the identity at `a = 2`: `50 = 2 · 5²` and `99 = 9 · 11`. -/
example : c 2 + 1 = 2 * (2 * 2 + 1) ^ 2 ∧ 2 * c 2 + 1 = (4 * 2 + 1) * (4 * 2 + 3) := by
  decide

/-- `C(4,2) · C(12,6) · C(98,49) = C(6,3) · C(8,4) · C(100,50)`, from the module identity. -/
example : centralBinom 2 * centralBinom 6 * centralBinom 49 =
    centralBinom 3 * centralBinom 4 * centralBinom 50 :=
  centralBinom_identity 2

/-- The same instance, checked independently through factorials. -/
example : (4)! / (2 ! * 2 !) * ((12)! / (6 ! * 6 !)) * ((98)! / (49 ! * 49 !)) =
    (6)! / (3 ! * 3 !) * ((8)! / (4 ! * 4 !)) * ((100)! / (50 ! * 50 !)) := by
  decide +kernel

/-- `(M 2, N 2)` is a solution. -/
example : Disjoint (M 2) (N 2) ∧
    ∏ i ∈ M 2, centralBinom i = ∏ j ∈ N 2, centralBinom j :=
  mem_solutions 2 le_rfl

/- ## Why `a ≥ 2` -/

/-- At `a = 0` the two index sets coincide, so they are not disjoint. -/
example : M 0 = N 0 ∧ ¬ Disjoint (M 0) (N 0) := by decide

/-- At `a = 1`, `a + 1 = 2a`, so `N 1 = {2, 18}` has only two elements. -/
example : N 1 = {2, 18} ∧ (N 1).card = 2 := by decide

/-- At `a = 1` the Finset products differ: `C(2,1) · C(8,4) · C(34,17) = 326704870800` but
`C(4,2) · C(36,18) = 54450811800` (the identity's right side counts `C(4,2)` twice). -/
example : (2 : ℕ) * 70 * ((34)! / (17 ! * 17 !)) = 326704870800 ∧
    (6 : ℕ) * ((36)! / (18 ! * 18 !)) = 54450811800 := by
  decide +kernel

/-- So at `a = 1` the Finset products themselves differ: `(M 1, N 1)` is not a solution. -/
example : ∏ i ∈ M 1, centralBinom i ≠ ∏ j ∈ N 1, centralBinom j := by
  have hM : M 1 = {1, 4, 17} := rfl
  have hN : N 1 = {2, 18} := by decide
  rw [hM, hN, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [centralBinom, two_mul, choose_eq_factorial_div_factorial (le_add_self),
    add_tsub_cancel_right]
  decide +kernel

/- ## Injectivity -/

/-- The family is injective in `a`: `M 2 ≠ M 3`, as `M_injective` says. -/
example : M 2 ≠ M 3 := fun h => absurd (M_injective h) (by decide)

/-- `a` is the least element of `M a`. -/
example (a x : ℕ) (hx : x ∈ M a) : a ≤ x := le_of_mem_M hx

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos397.erdos_397' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos397.erdos_397

/--
info: 'ErdosSwarm.Results.erdos_397' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_397

/--
info: 'ErdosSwarm.Erdos397.centralBinom_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos397.centralBinom_identity

/--
info: 'ErdosSwarm.Erdos397.disjoint_M_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos397.disjoint_M_N

/--
info: 'ErdosSwarm.Erdos397.prod_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos397.prod_N

/--
info: 'ErdosSwarm.Erdos397.M_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos397.M_injective
