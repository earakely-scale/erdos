import ErdosSwarm

/-! Check the divisor endpoints, both ratio bounds, and the Formal Conjectures implication. -/

open ErdosSwarm.Erdos1099

example (n : ℕ) (hn : 0 < n) : Nat.nth (· ∣ n) 0 = 1 := nth_dvd_zero hn

example (n i : ℕ) (hn : 0 < n) (hi : i < n.divisors.card) : 0 < Nat.nth (· ∣ n) i :=
  nth_dvd_pos hn hi

example : Nat.nth (· ∣ 6) 3 = 6 := by
  have h := nth_dvd_last (n := 6) (by decide)
  rw [show (6 : ℕ).divisors.card = 4 by decide] at h
  exact h

example (n : ℕ) (hn : 0 < n) :
    (n.divisors.card : ℝ) - 1 + Real.log n ≤
      ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i :=
  ratio_sum_ge hn

example (n : ℕ) (hn : 0 < n) :
    (∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ _root_.Erdos1099.h 2 n - 1 :=
  ratio_sum_sub_le_h hn

example : (type_of% @_root_.Erdos1099.erdos_1099) →
    type_of% @_root_.Erdos1099.erdos_1099.variants.ratio_sum :=
  ratio_sum_of_erdos_1099

/-- info: 'ErdosSwarm.Erdos1099.ratio_sum_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1099.ratio_sum_ge

/-- info: 'ErdosSwarm.Erdos1099.ratio_sum_sub_le_h' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1099.ratio_sum_sub_le_h

/-- info: 'ErdosSwarm.Erdos1099.ratio_sum_of_erdos_1099' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1099.ratio_sum_of_erdos_1099
