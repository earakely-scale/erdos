import ErdosSwarm.Erdos929

/-!
# Density of four sets of multiples for Erdős #955

The multiples of 6, 20, 28 or 70 occupy 94 of the 420 residue classes in
one common period. Their union therefore has natural density 47/210.
-/

namespace ErdosSwarm.Erdos955

/-- The union of the multiples of 6, 20, 28 and 70 has natural density 47/210. -/
theorem hasDensity_multiples_6_20_28_70 :
    {n : ℕ | 6 ∣ n ∨ 20 ∣ n ∨ 28 ∣ n ∨ 70 ∣ n}.HasDensity (47 / 210 : ℝ) := by
  let p (n : ℕ) := 6 ∣ n ∨ 20 ∣ n ∨ 28 ∣ n ∨ 70 ∣ n
  have hper : Function.Periodic p 420 := by
    intro n
    simp only [p, Nat.dvd_add_left (by decide : 6 ∣ 420), Nat.dvd_add_left (by decide : 20 ∣ 420),
      Nat.dvd_add_left (by decide : 28 ∣ 420), Nat.dvd_add_left (by decide : 70 ∣ 420)]
  have hcount : Nat.count p 420 = 94 := by
    dsimp only [p]
    decide +kernel
  have hd := ErdosSwarm.Erdos929.hasDensity_of_periodic (by decide : 0 < 420) hper
  simpa only [hcount, Nat.cast_ofNat, show (94 / 420 : ℝ) = 47 / 210 by norm_num] using hd

end ErdosSwarm.Erdos955
