import ErdosSwarm

/-! # Checking `f(2) = 2` and part (ii) of Erdős Problem 650 -/

/-- The definition of `f` used in the module is the FC one. -/
example (m : ℕ) : _root_.Erdos650.f m = sSup {r | ErdosSwarm.Erdos650.Good m r} := rfl

/-- Every admissible `r` is at most `m`. -/
example {m r : ℕ} (h : ErdosSwarm.Erdos650.Good m r) : r ≤ m :=
  ErdosSwarm.Erdos650.le_of_good h

/-- Hence `f m ≤ m` whenever some `r` is admissible (and in fact for every `m`). -/
example {m : ℕ} (_h : ∃ r, ErdosSwarm.Erdos650.Good m r) : _root_.Erdos650.f m ≤ m :=
  ErdosSwarm.Erdos650.f_le m

example (m : ℕ) : _root_.Erdos650.f m ≤ m := ErdosSwarm.Erdos650.f_le m

/-- Two distinct divisors and two distinct multiples always exist for `|A| = 2`. -/
example : ErdosSwarm.Erdos650.Good 2 2 := ErdosSwarm.Erdos650.good_two_two

/-- The value `f 2 = 2`. -/
example : _root_.Erdos650.f 2 = 2 := ErdosSwarm.Erdos650.f_two

/-- `f 2 > √2`. -/
example : Real.sqrt 2 < (_root_.Erdos650.f 2 : ℝ) := by
  rw [ErdosSwarm.Erdos650.f_two]
  push_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- The exported theorem, by `type_of%`. -/
example : type_of% @_root_.Erdos650.erdos_650.parts.ii :=
  ErdosSwarm.Results.erdos_650_parts_ii

/-- The same statement written out. -/
example : ¬ ∀ m : ℕ, (_root_.Erdos650.f m : ℝ) ≤ Real.sqrt m :=
  ErdosSwarm.Erdos650.parts_ii

#print axioms ErdosSwarm.Erdos650.parts_ii
#print axioms ErdosSwarm.Erdos650.f_two
#print axioms ErdosSwarm.Results.erdos_650_parts_ii
