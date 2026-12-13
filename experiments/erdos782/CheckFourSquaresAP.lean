import ErdosSwarm

/-!
# Check: Erdős #782, four squares in arithmetic progression, reduced to the descent step

`ErdosSwarm.Erdos782FourSquaresAP` proves FC's `erdos_782.variants.no_four_term_ap` from
`DescentStep` and shows the two are equivalent. `DescentStep` says that no positive coprime
`u, v` have both `u² + v²` and `u² + 4uv + v²` square. Its proof (the descent) is separate
work, so the FC statement is not exported to `Results` yet.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos782/CheckFourSquaresAP.lean`
-/

namespace ErdosSwarm.Erdos782FourSquaresAP

-- The hypothesis, written out in full.
example : DescentStep ↔ ∀ u v N M : ℤ, 0 < u → 0 < v → IsCoprime u v →
    u ^ 2 + v ^ 2 = N ^ 2 → u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2 → False := Iff.rfl

-- FC's `variants.no_four_term_ap`, written out in full, from `DescentStep`.
example (H : DescentStep) : Set.IsAPOfLengthFree {n : ℕ | IsSquare n} 4 :=
  erdos_782_no_four_term_ap_of_descentStep H

-- The same through `type_of%`, and the equivalence.
example (H : DescentStep) : type_of% @_root_.Erdos782.erdos_782.variants.no_four_term_ap :=
  erdos_782_no_four_term_ap_of_descentStep H
example : Set.IsAPOfLengthFree {n : ℕ | IsSquare n} 4 ↔ DescentStep :=
  no_four_term_ap_iff_descentStep

-- The integer form: no `0 ≤ A < C` with `A² + C² = 2B²` and `B² + D² = 2C²`.
example (H : DescentStep) {A B C D : ℤ} (hA0 : 0 ≤ A) (hAC : A < C)
    (h1 : A ^ 2 + C ^ 2 = 2 * B ^ 2) (h2 : B ^ 2 + D ^ 2 = 2 * C ^ 2) : False :=
  no_four_sq_ap_of_descentStep H hA0 hAC h1 h2

-- Three squares can be in progression (`1, 25, 49` from `u = 3`, `v = 4`, `N = 5`), but the
-- fourth term `u² + 4uv + v² = 73` is not a square.
example : (4 - 3 : ℤ) ^ 2 + 2 * 3 * 4 = 5 ^ 2 ∧ (5 : ℤ) ^ 2 + 2 * 3 * 4 = (3 + 4) ^ 2 ∧
    (3 : ℤ) ^ 2 + 4 * 3 * 4 + 4 ^ 2 = 73 := by norm_num
example : ¬ IsSquare (73 : ℕ) := by
  rintro ⟨r, hr⟩
  have : r ≤ 9 := by nlinarith
  interval_cases r <;> omega

-- `{1, 25, 49, 73}` has four elements, so it is an `IsAPOfLength _ 4`.
example : ENat.card {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 4), 1 + n • 24 = x} = 4 :=
  card_ap_four (by norm_num)

/--
info: 'ErdosSwarm.Erdos782FourSquaresAP.erdos_782_no_four_term_ap_of_descentStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos782FourSquaresAP.erdos_782_no_four_term_ap_of_descentStep

/--
info: 'ErdosSwarm.Erdos782FourSquaresAP.no_four_term_ap_iff_descentStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos782FourSquaresAP.no_four_term_ap_iff_descentStep

end ErdosSwarm.Erdos782FourSquaresAP
