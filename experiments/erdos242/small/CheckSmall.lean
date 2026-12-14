import ErdosSwarm

/-!
Fixture for Erdős #242 (Erdős–Straus, open): `ErdosSwarm.Erdos242Small` proves FC's body of
`Erdos242.erdos_242` for every `2 < n ≤ 1000000`, from `Erdos242Classes` outside Mordell's six
classes mod 840 and from a kernel-checked witness table inside them. Run from the repository root
with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos242Small

namespace Erdos242

-- FC's body, token for token (FC 242.lean:40-42, inside `namespace Erdos242`), for `n ≤ 10⁶`
example (n : ℕ) (hn : 2 < n) (hN : n ≤ 1000000) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z :=
  erdos_242_of_le n hn hN

end Erdos242

-- the `type_of%` form is FC's statement at `n`
example (n : ℕ) (hN : n ≤ 1000000) : type_of% (_root_.Erdos242.erdos_242 n) :=
  erdos_242_type_of_le n hN

-- the table has one entry per (q, r) with 840 q + r < 840 * 1191 = 1000440
example : cert.length = 6 * 1191 := cert_length
example : nOf 0 = 1 ∧ nOf 1 = 121 ∧ nOf 5 = 529 ∧ nOf 6 = 841 ∧ nOf (6 * 1190 + 5) = 1000129 := by
  decide

-- the smallest values in Mordell's classes, and the largest one in range
example : ErdosSwarm.Erdos242Classes.ES 121 := erdos_242_of_le 121 (by norm_num) (by norm_num)
example : ErdosSwarm.Erdos242Classes.ES 1009 := erdos_242_of_le 1009 (by norm_num) (by norm_num)
example : ErdosSwarm.Erdos242Classes.ES 999961 :=
  erdos_242_of_le 999961 (by norm_num) (by norm_num)

/--
info: 'ErdosSwarm.Erdos242Small.erdos_242_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_242_of_le

/--
info: 'ErdosSwarm.Erdos242Small.erdos_242_type_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_242_type_of_le
