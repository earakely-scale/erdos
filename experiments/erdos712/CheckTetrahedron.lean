import ErdosSwarm

/-! # Finite bounds for tetrahedron-free triple systems -/

open ErdosSwarm.Erdos712 Hypergraph

example (n : ℕ) : cliqueExtremalNumber n 3 4 * 9 ≤ n.choose 2 * (2 * n - 3) :=
  cliqueExtremalNumber_three_four_mul_nine_le n

example : cliqueExtremalNumber 2 3 4 = 0 := by
  have h := cliqueExtremalNumber_three_four_mul_nine_le 2
  change cliqueExtremalNumber 2 3 4 * 9 ≤ 1 at h
  omega

example : cliqueExtremalNumber 4 3 4 ≤ 3 := by
  have h := cliqueExtremalNumber_three_four_mul_nine_le 4
  change cliqueExtremalNumber 4 3 4 * 9 ≤ 30 at h
  omega

example : cliqueExtremalNumber 5 3 4 ≤ 7 := by
  have h := cliqueExtremalNumber_three_four_mul_nine_le 5
  change cliqueExtremalNumber 5 3 4 * 9 ≤ 70 at h
  omega

example : cliqueExtremalNumber 6 3 4 ≤ 15 := by
  have h := cliqueExtremalNumber_three_four_mul_nine_le 6
  change cliqueExtremalNumber 6 3 4 * 9 ≤ 135 at h
  omega

/--
info: 'ErdosSwarm.Erdos712.cliqueExtremalNumber_three_four_mul_nine_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.cliqueExtremalNumber_three_four_mul_nine_le
