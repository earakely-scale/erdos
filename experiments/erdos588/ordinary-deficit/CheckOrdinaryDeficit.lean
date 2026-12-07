import ErdosSwarm

/-!
# Fixture for t-897b0c77c3: ordinary lines give a strict pair bound for `3 ≤ k < n` (Erdős #588)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos588/ordinary-deficit/CheckOrdinaryDeficit.lean`

Part 1 identifies the upstream `ordinaryLines` of a finite configuration with
`linesWithPointsFor 2`. Part 2 checks the two-richness pair count. Part 3 checks the two displayed
inequalities for all `3 ≤ k < n`, with the upstream names written out, and specializes them to
`k = 4`, `n = 9`: `6 * f₄(9) < 36`.
-/

open EuclideanGeometry

/- ## 1. Ordinary lines are the lines with exactly two points -/

example (s : Finset ℝ²) :
    ((ordinaryLines s : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 2 (s : Set ℝ²) :=
  ErdosSwarm.Erdos588.coe_ordinaryLines_eq_linesWithPointsFor_two s

example (s : Finset ℝ²) :
    (ordinaryLines s).card = (linesWithPointsFor 2 (s : Set ℝ²)).ncard :=
  ErdosSwarm.Erdos588.card_ordinaryLines_eq_ncard s

/- ## 2. Pair counting with two richnesses -/

example {j k : ℕ} (hjk : j ≠ k) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor j S).ncard * (j * (j - 1)) +
        (linesWithPointsFor k S).ncard * (k * (k - 1)) ≤ S.ncard * (S.ncard - 1) :=
  ErdosSwarm.Erdos588.ncard_linesWithPointsFor_mul_add_le hjk hS

example {k : ℕ} (hk : k ≠ 2) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor 2 S).ncard + k.choose 2 * (linesWithPointsFor k S).ncard ≤
      S.ncard.choose 2 :=
  ErdosSwarm.Erdos588.ncard_two_add_choose_two_mul_ncard_le hk hS

/- ## 3. The two displayed inequalities, for all `3 ≤ k < n` -/

/-- The deficit bound: `f(n) + C(k, 2) f_k(n) ≤ C(n, 2)`. -/
example (k n : ℕ) (hk : 3 ≤ k) (hkn : k < n) :
    _root_.Erdos210.f n + k.choose 2 * _root_.Erdos588.numLinesWithPointsMax k n ≤ n.choose 2 :=
  ErdosSwarm.Erdos588.f_add_choose_two_mul_numLinesWithPointsMax_le hk hkn

/-- The strict pair bound: `C(k, 2) f_k(n) < C(n, 2)`. -/
example (k n : ℕ) (hk : 3 ≤ k) (hkn : k < n) :
    k.choose 2 * _root_.Erdos588.numLinesWithPointsMax k n < n.choose 2 :=
  ErdosSwarm.Erdos588.choose_two_mul_numLinesWithPointsMax_lt hk hkn

/-- The instance `k = 4`, `n = 9`: `f(9) + 6 f₄(9) ≤ 36`. -/
example : _root_.Erdos210.f 9 + 6 * _root_.Erdos588.numLinesWithPointsMax 4 9 ≤ 36 := by
  have h := ErdosSwarm.Erdos588.f_add_choose_two_mul_numLinesWithPointsMax_le
    (k := 4) (n := 9) (by norm_num) (by norm_num)
  simpa [Nat.choose_two_right] using h

/-- The instance `k = 4`, `n = 9`: `6 f₄(9) < 36`, so `f₄(9) ≤ 5`. -/
example : 6 * _root_.Erdos588.numLinesWithPointsMax 4 9 < 36 := by
  have h := ErdosSwarm.Erdos588.choose_two_mul_numLinesWithPointsMax_lt
    (k := 4) (n := 9) (by norm_num) (by norm_num)
  simpa [Nat.choose_two_right] using h

example : _root_.Erdos588.numLinesWithPointsMax 4 9 ≤ 5 := by
  have h := ErdosSwarm.Erdos588.choose_two_mul_numLinesWithPointsMax_lt
    (k := 4) (n := 9) (by norm_num) (by norm_num)
  simp [Nat.choose_two_right] at h
  omega

#print axioms ErdosSwarm.Erdos588.coe_ordinaryLines_eq_linesWithPointsFor_two
#print axioms ErdosSwarm.Erdos588.ncard_linesWithPointsFor_mul_add_le
#print axioms ErdosSwarm.Erdos588.f_add_choose_two_mul_numLinesWithPointsMax_le
#print axioms ErdosSwarm.Erdos588.choose_two_mul_numLinesWithPointsMax_lt
