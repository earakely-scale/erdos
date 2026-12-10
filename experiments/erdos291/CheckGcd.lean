import ErdosSwarm

/-!
# Root-import checks for Erdős #291(ii)
-/

namespace Erdos291

example :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite :=
  ErdosSwarm.Results.erdos_291_parts_ii

example : 3 ∣ Nat.gcd (a 6) (L 6) :=
  ErdosSwarm.Erdos291.three_dvd_gcd (m := 1) (by decide)

example : Nat.gcd (a 6) (L 6) = 3 := by decide

end Erdos291

/-- info: 'ErdosSwarm.Erdos291.three_dvd_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos291.three_dvd_gcd

/-- info: 'ErdosSwarm.Erdos291.parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos291.parts_ii

/-- info: 'ErdosSwarm.Results.erdos_291_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_291_parts_ii
