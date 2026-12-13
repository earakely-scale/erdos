import ErdosSwarm

/-!
Fixture for Erdős #835: Johnson's bound `α(J(n, k)) ≤ johnsonBound n 4 k` and its consequence
`k + 1 < χ(J(2k, k))` for every odd `k > 2`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos835.indepNum_johnson_le_johnsonBound :=
  ErdosSwarm.Results.erdos_835_indepNum_johnson_le_johnsonBound

example : type_of% @_root_.Erdos835.indepNum_johnson_le_johnsonBound :=
  ErdosSwarm.Erdos835.indepNum_johnson_le_johnsonBound

example : type_of% @_root_.Erdos835.johnson_chromaticNumber_odd :=
  ErdosSwarm.Results.erdos_835_johnson_chromaticNumber_odd

example : type_of% @_root_.Erdos835.johnson_chromaticNumber_odd :=
  ErdosSwarm.Erdos835.johnson_chromaticNumber_odd

example : type_of% @_root_.Erdos835.div_johnsonBound_le_chromaticNum_johnson :=
  ErdosSwarm.Erdos835.div_johnsonBound_le_chromaticNum_johnson

example : type_of% @_root_.Erdos835.chromaticNumber_johnson_2k_k_lower_bound_odd :=
  ErdosSwarm.Erdos835.chromaticNumber_johnson_2k_k_lower_bound_odd

open Finset SimpleGraph
open scoped Nat

namespace Erdos835

variable {n k : ℕ}

-- the FC statements, token for token (FC 835.lean:107 and 140-141, inside `namespace Erdos835`,
-- under FC's `open Finset SimpleGraph`, `open scoped Nat` and `variable {n k : ℕ}`)
example : α(J(n, k)) ≤ johnsonBound n 4 k :=
  ErdosSwarm.Results.erdos_835_indepNum_johnson_le_johnsonBound

example (k : ℕ) (hk : 2 < k) (h : Odd k) :
    k + 1 < J(2 * k, k).chromaticNumber :=
  ErdosSwarm.Results.erdos_835_johnson_chromaticNumber_odd k hk h

end Erdos835

-- `johnsonBound 6 4 3 = 4`, so at most `4` triples in `Fin 6` meet pairwise in at most one point
example : Erdos835.johnsonBound 6 4 3 = 4 := by decide

example : α(J(6, 3)) ≤ 4 :=
  (ErdosSwarm.Erdos835.indepNum_le_johnsonBound 6 3).trans_eq (by decide)

-- the general counting form, on a family of `3`-subsets of a `6`-set
example (U : Finset (Fin 9)) (hU : #U = 6) (C : Finset (Finset (Fin 9)))
    (hC : ∀ s ∈ C, s ⊆ U ∧ #s = 3) (hCC : ∀ s ∈ C, ∀ t ∈ C, s ≠ t → #(s ∩ t) + 2 ≤ 3) :
    #C ≤ 4 :=
  (ErdosSwarm.Erdos835.card_le_johnsonBound 6 3 U hU C hC hCC).trans_eq (by decide)

-- the odd cases `k = 3` and `k = 301` (the latter outside upstream's `k ≤ 300` range)
example : 3 + 1 < J(2 * 3, 3).chromaticNumber :=
  ErdosSwarm.Erdos835.johnson_chromaticNumber_odd 3 (by norm_num) (by decide)

example : 301 + 1 < J(2 * 301, 301).chromaticNumber :=
  ErdosSwarm.Erdos835.johnson_chromaticNumber_odd 301 (by norm_num) (by decide)

-- the counting step: `(k + 1) · johnsonBound (2k) 4 k < C(2k, k)` for odd `k ≥ 3`
example : (5 + 1) * Erdos835.johnsonBound (2 * 5) 4 5 < (2 * 5).choose 5 :=
  ErdosSwarm.Erdos835.mul_johnsonBound_lt_choose 5 (by norm_num) (by decide)

example : Erdos835.johnsonBound 10 4 5 = 36 ∧ (10).choose 5 = 252 := by decide

/--
info: 'ErdosSwarm.Erdos835.indepNum_johnson_le_johnsonBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos835.indepNum_johnson_le_johnsonBound

/--
info: 'ErdosSwarm.Erdos835.johnson_chromaticNumber_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos835.johnson_chromaticNumber_odd
