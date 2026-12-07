import ErdosSwarm

/-!
# Check: Erdős #667, the lower Ramsey exponent `1/(p-1) ≤ c(p, 1)`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos667/ramsey-lower/CheckRamseyLower.lean`

This is the lower half of FC's `erdos_667.variants.ramsey_bounds` (pinned 667.lean, line 110),
for every `p ≥ 2`. The upper half `c(p, 1) ≤ 2/(p+1)` is not proved, so nothing is added to
Results.lean.
-/

open Erdos667

-- The general lower bound, written out with FC's `c`.
example (p : ℕ) (hp : 2 ≤ p) : 1 / ((p : ℝ) - 1) ≤ _root_.Erdos667.c p 1 :=
  ErdosSwarm.Erdos667.ramsey_lower hp

-- Equality at `p = 2` (where FC's upper bound `2/(p+1)` fails), and `c(p, q) ≤ 1` in general.
example : c 2 1 = 1 := ErdosSwarm.Erdos667.c_two_one
example (p q : ℕ) : c p q ≤ 1 := ErdosSwarm.Erdos667.c_le_one p q

-- `p = 3`: `1/2 ≤ c(3, 1)` (triangle-free complements; FC's conjectured range is `[1/2, 1/2]`).
example : (1 / 2 : ℝ) ≤ c 3 1 := by
  have h := ErdosSwarm.Erdos667.ramsey_lower (p := 3) (by norm_num)
  norm_num at h ⊢
  exact h

-- The finite bounds, for every `p ≥ 2` and `n ≥ 1`.
example (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) : n < (H p 1 n + p - 1).choose (p - 1) :=
  ErdosSwarm.Erdos667.lt_choose_H hp hn
example (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) : n < (p * H p 1 n) ^ (p - 1) :=
  ErdosSwarm.Erdos667.lt_pow_H hp hn
example (p n : ℕ) (hp : 2 ≤ p) (hn : 2 ≤ n) :
    1 / ((p : ℝ) - 1) - Real.log p / Real.log n ≤ Real.log (H p 1 n) / Real.log n :=
  ErdosSwarm.Erdos667.ratio_ge hp hn

-- A numerical instance: `100 < C(H(100; 3, 1) + 2, 2)` forces `H(100; 3, 1) ≥ 13`, since
-- `C(14, 2) = 91 ≤ 100`. So every graph on 100 vertices with no independent 3-set has a `K₁₃`.
example : 100 < (H 3 1 100 + 3 - 1).choose (3 - 1) :=
  ErdosSwarm.Erdos667.lt_choose_H (by norm_num) (by norm_num)
example : 13 ≤ H 3 1 100 := by
  have h := ErdosSwarm.Erdos667.lt_choose_H (p := 3) (n := 100) (by norm_num) (by norm_num)
  by_contra! hlt
  have hmono : (H 3 1 100 + 3 - 1).choose (3 - 1) ≤ (14 : ℕ).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have h91 : (14 : ℕ).choose 2 = 91 := by rw [Nat.choose_two_right]
  omega
-- The polynomial form at the same point: `100 < (3 H)^(3-1)`.
example : 100 < (3 * H 3 1 100) ^ (3 - 1) :=
  ErdosSwarm.Erdos667.lt_pow_H (by norm_num) (by norm_num)

#print axioms ErdosSwarm.Erdos667.ramsey_lower
#print axioms ErdosSwarm.Erdos667.c_two_one
#print axioms ErdosSwarm.Erdos667.lt_choose_H
#print axioms ErdosSwarm.Erdos667.lt_pow_H
#print axioms ErdosSwarm.Erdos667.ratio_ge
