import ErdosSwarm

/-! Check all large binary orders and the first two exponents. -/
open ErdosSwarm.Erdos30

example (n : ℕ) (hn : 45 ≤ n) :
    2^n+1 ≤ _root_.Erdos30.h ((2^n)^2-2^n-1) := binary_three_bound n hn

example (n : ℕ) (hn : 45 ≤ n) (h : 2^n % 7 = 2) :
    2^n+1 ≤ _root_.Erdos30.h ((2^n)^2-2^n-3) := binary_five_bound n hn h

example (n : ℕ) (hn : 45 ≤ n) :
    let N : ℕ := (2^n)^2-2^n-1
    Real.sqrt N + 3/2 < (_root_.Erdos30.h N : ℝ) := binary_strict_gain n hn

example : 2^45+1 ≤ _root_.Erdos30.h ((2^45)^2-2^45-1) := binary_three_bound 45 le_rfl

example : 2^46+1 ≤ _root_.Erdos30.h ((2^46)^2-2^46-3) :=
  binary_five_bound 46 (by decide) (by decide)

#print axioms ErdosSwarm.Erdos30.binary_three_bound
#print axioms ErdosSwarm.Erdos30.binary_five_bound
#print axioms ErdosSwarm.Erdos30.binary_strict_gain
