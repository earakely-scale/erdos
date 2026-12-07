import ErdosSwarm

/-!
# Check: Erdős #12, `Erdos12.isGood_example`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos12/good-example/CheckGoodExample.lean`
-/

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos12.isGood_example :=
  ErdosSwarm.Results.erdos_12_isGood_example

-- The same statement, written out token for token as in FC.
example : _root_.Erdos12.IsGood {p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)} :=
  ErdosSwarm.Erdos12.isGood_example

-- The key step: a prime `p ≡ 3 (mod 4)` dividing `q² + r²` divides `r` (and, by symmetry, `q`).
example (q r : ℕ) (h : 7 ∣ q ^ 2 + r ^ 2) : 7 ∣ r :=
  ErdosSwarm.Erdos12.dvd_of_dvd_sq_add_sq (by norm_num) (by norm_num) h

-- So for a prime `r`, `p ∣ q² + r²` forces `r = p` (here `p = 11`).
example (q r : ℕ) (hr : r.Prime) (h : 11 ∣ q ^ 2 + r ^ 2) : r = 11 :=
  ErdosSwarm.Erdos12.eq_of_dvd_sq_add_sq (by norm_num) (by norm_num) hr h

-- Instances: `9 = 3²` does not divide `7² + 11² = 170`, nor `49 = 7²` divide `11² + 19² = 482`.
example : ¬ 3 ^ 2 ∣ 7 ^ 2 + 11 ^ 2 :=
  ErdosSwarm.Erdos12.not_sq_dvd_sq_add_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : ¬ 7 ^ 2 ∣ 11 ^ 2 + 19 ^ 2 :=
  ErdosSwarm.Erdos12.not_sq_dvd_sq_add_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The hypothesis `p ≡ 3 (mod 4)` matters: `5 ∣ 1² + 2²` and `5 ∤ 2`, `25 ∣ 3² + 4²`.
example : 5 ∣ 1 ^ 2 + 2 ^ 2 ∧ ¬ 5 ∣ 2 := by decide
example : 5 ^ 2 ∣ 3 ^ 2 + 4 ^ 2 := by decide

-- Members of the set: `9` and `121` are in it, and it has elements above every bound.
example : (9 : ℕ) ∈ ({p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)} : Set ℕ) :=
  ⟨3, by decide, by norm_num, by norm_num⟩
example : (121 : ℕ) ∈ ({p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)} : Set ℕ) :=
  ⟨11, by decide, by norm_num, by norm_num⟩
example (n : ℕ) : ∃ p > n, p.Prime ∧ p % 4 = 3 :=
  ErdosSwarm.Erdos12.exists_prime_gt_mod_four_eq_three n

#print axioms ErdosSwarm.Results.erdos_12_isGood_example
#print axioms ErdosSwarm.Erdos12.isGood_example
#print axioms ErdosSwarm.Erdos12.eq_of_dvd_sq_add_sq
