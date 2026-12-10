import ErdosSwarm

/-! Checks for the cap-four radix classification and the uniqueness of `digits19`. -/

open Finset ErdosSwarm.Erdos28Windows

-- The two theorems, with `GoodDigits q 4 D` unfolded.
example {q : ℕ} (hq : 0 < q) :
    (∃ D : Finset ℕ, D ⊆ range q ∧ (∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) ∧
      ∀ r < q, (digitResiduePairs q D r).card ≤ 4) ↔ q ≤ 15 ∨ q = 19 :=
  exists_goodDigits_four_iff hq

example (D : Finset ℕ) :
    (D ⊆ range 19 ∧ (∀ r < 19, ∃ d ∈ D, ∃ e ∈ D, d + e = r) ∧
      ∀ r < 19, (digitResiduePairs 19 D r).card ≤ 4) ↔ D = {0, 1, 3, 4, 8, 10, 14} :=
  goodDigits_nineteen_four_iff D

-- The radices 1, 15, 16, 18, 19, 20 and 57.
example : ∃ D, GoodDigits 1 4 D := (exists_goodDigits_four_iff (by norm_num)).mpr (by norm_num)
example : ∃ D, GoodDigits 15 4 D := (exists_goodDigits_four_iff (by norm_num)).mpr (by norm_num)
example : ¬ ∃ D, GoodDigits 16 4 D := fun h => by
  have := (exists_goodDigits_four_iff (by norm_num)).mp h; omega
example : ¬ ∃ D, GoodDigits 18 4 D := fun h => by
  have := (exists_goodDigits_four_iff (by norm_num)).mp h; omega
example : ∃ D, GoodDigits 19 4 D := (exists_goodDigits_four_iff (by norm_num)).mpr (by norm_num)
example : ¬ ∃ D, GoodDigits 20 4 D := fun h => by
  have := (exists_goodDigits_four_iff (by norm_num)).mp h; omega
example : ¬ ∃ D, GoodDigits 57 4 D := fun h => by
  have := (exists_goodDigits_four_iff (by norm_num)).mp h; omega

-- Witnesses from `WITNESS` in experiments/erdos28/cap_four_moduli/classify.py.
example : GoodDigits 1 4 {0} := mem_digitBases_iff.mp (by decide +kernel)
example : GoodDigits 15 4 {0, 1, 2, 5, 6, 8} := mem_digitBases_iff.mp (by decide +kernel)

-- The good-set counts for q = 1, …, 15 listed in experiments/erdos28/cap_four_moduli/NOTE.md.
example : (List.range' 1 15).map (fun q => (digitBases q 4).length) =
    [1, 1, 2, 3, 5, 5, 5, 10, 10, 9, 8, 5, 8, 3, 5] := by decide +kernel

-- Uniqueness at q = 19 rejects a neighbour of `digits19`.
example : ¬ GoodDigits 19 4 {0, 1, 3, 4, 8, 10, 15} := by
  rw [goodDigits_nineteen_four_iff]; decide

/-- info: 'ErdosSwarm.Erdos28Windows.exists_goodDigits_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_goodDigits_four_iff

/-- info: 'ErdosSwarm.Erdos28Windows.goodDigits_nineteen_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goodDigits_nineteen_four_iff
