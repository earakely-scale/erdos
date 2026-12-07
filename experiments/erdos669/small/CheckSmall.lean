import ErdosSwarm

/-! Root-import checks for the small point sets in Erdős #669. -/

open ErdosSwarm.Erdos669

example {k n : ℕ} (h : n < k) : _root_.Erdos669.maxLinesAtLeast k n = 0 :=
  maxLinesAtLeast_eq_zero_of_lt h

example {k n : ℕ} (h : n < k) : _root_.Erdos669.maxLinesExactly k n = 0 :=
  maxLinesExactly_eq_zero_of_lt h

example {k : ℕ} (hk : 2 ≤ k) : _root_.Erdos669.maxLinesAtLeast k k = 1 :=
  maxLinesAtLeast_self hk

example {k : ℕ} (hk : 2 ≤ k) : _root_.Erdos669.maxLinesExactly k k = 1 :=
  maxLinesExactly_self hk

example : _root_.Erdos669.maxLinesAtLeast 5 3 = 0 := maxLinesAtLeast_eq_zero_of_lt (by decide)

example : _root_.Erdos669.maxLinesExactly 4 4 = 1 := maxLinesExactly_self (by decide)

#print axioms maxLinesAtLeast_eq_zero_of_lt
#print axioms maxLinesExactly_eq_zero_of_lt
#print axioms maxLinesAtLeast_self
#print axioms maxLinesExactly_self
