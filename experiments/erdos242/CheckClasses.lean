import ErdosSwarm

/-!
Fixture for Erdős #242 (Erdős–Straus, open): `ErdosSwarm.Erdos242Classes` proves FC's body of
`Erdos242.erdos_242` for every `n > 2` with `n % 24 ≠ 1`, and for every `n > 2` outside Mordell's
six classes `1, 121, 169, 289, 361, 529` mod 840. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos242Classes

namespace Erdos242

-- FC's body, token for token (FC 242.lean:40-42, inside `namespace Erdos242`), for `n % 24 ≠ 1`
example (n : ℕ) (hn : 2 < n) (h24 : n % 24 ≠ 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z :=
  erdos_242_of_mod_24 n hn h24

-- the same body outside Mordell's six classes mod 840
example (n : ℕ) (hn : 2 < n) (h840 : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z :=
  erdos_242_of_mod_840 n hn h840

end Erdos242

-- the `type_of%` forms are FC's statement at `n`
example (n : ℕ) (h24 : n % 24 ≠ 1) : type_of% (_root_.Erdos242.erdos_242 n) :=
  erdos_242_type_of n h24
example (n : ℕ) (h840 : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    type_of% (_root_.Erdos242.erdos_242 n) :=
  erdos_242_type_of_mod_840 n h840

-- the excluded classes are exactly the six squares mod 840 that are `1 mod 24`, `±1 mod 5` and
-- `1, 2, 4 mod 7`; the smallest open `n` is `1`, then `121`
example : (Finset.range 840).filter (fun r => r % 24 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 4) ∧
    (r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 4)) = {1, 121, 169, 289, 361, 529} := by decide +kernel

-- one instance per identity
example : ES 4 := es_even 2 le_rfl
example : ES 7 := es_three_mod_four 1
example : ES 13 := es_five_mod_eight 1
example : ES 5 := es_two_mod_three 1 le_rfl
example : ES 9 := es_three_dvd 3 (by norm_num)
example : ES 145 := es_five_dvd 29 (by norm_num)
example : ES 217 := es_seven_dvd 31 (by norm_num)
example : ES 73 := es_33_mod_40 1
example : ES 97 := es_97_mod_120 0
example : ES 73 := es_17_mod_28 2
example : ES 97 := es_41_mod_56 1
example : ES 145 := es_five_mod_seven 20 (by norm_num)

-- a concrete Mordell-class value: n = 1009 (1009 % 840 = 169) is not covered
example : (1009 : ℕ) % 840 ∈ ({1, 121, 169, 289, 361, 529} : Finset ℕ) := by decide

/--
info: 'ErdosSwarm.Erdos242Classes.erdos_242_of_mod_840' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_242_of_mod_840

/--
info: 'ErdosSwarm.Erdos242Classes.erdos_242_type_of_mod_840' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_242_type_of_mod_840

/--
info: 'ErdosSwarm.Erdos242Classes.erdos_242_type_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_242_type_of
