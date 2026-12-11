import ErdosSwarm

/-! # Checking the Erdős–Surányi bound `√m ≤ f(m)` of Erdős Problem 650 -/

open ErdosSwarm.Erdos650

/-- `⌈√m⌉` is admissible for every `m`. -/
example (m : ℕ) : Good m ⌈Real.sqrt m⌉₊ := Suranyi.good_ceil_sqrt m

/-- Degenerate cases: `m = 0`, `m = 1` and the special case `m = 2`. -/
example : Good 0 0 := by simpa using Suranyi.good_ceil_sqrt 0
example : Good 1 1 := by simpa using Suranyi.good_ceil_sqrt 1
example : 2 ≤ _root_.Erdos650.f 2 := by
  have h := Suranyi.f_ge_ceil_sqrt 2
  have : ⌈Real.sqrt ((2 : ℕ) : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    push_cast
    constructor
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  omega

/-- The counting step at its smallest values. -/
example : (1 : ℕ) ≤ 1 ^ 2 := Suranyi.le_sq_of_count (k := 1) (by decide) (by decide) (by omega)
example : (5 : ℕ) ≤ 3 ^ 2 := Suranyi.le_sq_of_count (k := 3) (by decide) (by decide) (by omega)

/-- The integer bound, and `f 9 ≥ 3`. -/
example (m : ℕ) : ⌈Real.sqrt m⌉₊ ≤ _root_.Erdos650.f m := Suranyi.f_ge_ceil_sqrt m
example : 3 ≤ _root_.Erdos650.f 9 := by
  have h := Suranyi.f_ge_ceil_sqrt 9
  have : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this] at h
  simpa using h

/-- The exported theorem, by `type_of%`. -/
example : type_of% @_root_.Erdos650.erdos_650.variants.erdos_suranyi :=
  ErdosSwarm.Results.erdos_650_variants_erdos_suranyi

/-- The same statement written out. -/
example (m : ℕ) : Real.sqrt m ≤ (_root_.Erdos650.f m : ℝ) :=
  ErdosSwarm.Erdos650.Suranyi.erdos_suranyi m

/-- The definition of `f` is the FC one. -/
example (m : ℕ) : _root_.Erdos650.f m = sSup {r | Good m r} := rfl

/--
info: 'ErdosSwarm.Erdos650.Suranyi.erdos_suranyi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos650.Suranyi.erdos_suranyi

/--
info: 'ErdosSwarm.Erdos650.Suranyi.good_ceil_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos650.Suranyi.good_ceil_sqrt

/--
info: 'ErdosSwarm.Results.erdos_650_variants_erdos_suranyi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_650_variants_erdos_suranyi
