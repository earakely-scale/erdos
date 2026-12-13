import ErdosSwarm.Erdos28BaseFiveReset

/-!
# Shifted representation counts across a common reset digit for Erdős #28

Let `R(n)` count ordered representations by two numbers with base-five digits in
`{0, 1, 3}`. Fix `x + h < 5 ^ k`, a reset digit `r ∈ {3, 4}`, and put
`u = x + 5 ^ k * r` and `T = 5 ^ (k + 1)`. Every shift `u + i` with `i ≤ h` has the
same digit `r` in position `k`, so `R(u + i + T * m) = R(u + i) * R(m)` for every
high part `m`. Hence the vectors `(R(u + i + T * m))_{i ≤ h}` are proportional for
all `m`, which gives the cross-product identity below.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- Each shift `u + i` with `i ≤ h` factors through the common reset digit. -/
theorem sumRep_baseFive_shift_mul_of_reset {k x h r : ℕ} (hxh : x + h < 5 ^ k)
    (hr : r ∈ ({3, 4} : Finset ℕ)) (m : ℕ) {i : ℕ} (hi : i ≤ h) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i + 5 ^ (k + 1) * m) =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i) *
        sumRep (digitFamily 5 {0, 1, 3}) m := by
  have hn : x + i < 5 ^ k := by omega
  have e : x + 5 ^ k * r + i = x + i + 5 ^ k * r := by omega
  rw [e]
  exact sumRep_baseFive_mul_of_reset hn hr m

/-- Two high parts `m`, `m'` give proportional counts at any two shifts `i, j ≤ h`. -/
theorem sumRep_baseFive_cross_shift_of_reset {k x h r : ℕ} (hxh : x + h < 5 ^ k)
    (hr : r ∈ ({3, 4} : Finset ℕ)) (m m' : ℕ) {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + j + 5 ^ (k + 1) * m') =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + j + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + i + 5 ^ (k + 1) * m') := by
  rw [sumRep_baseFive_shift_mul_of_reset hxh hr m hi,
    sumRep_baseFive_shift_mul_of_reset hxh hr m' hj,
    sumRep_baseFive_shift_mul_of_reset hxh hr m hj,
    sumRep_baseFive_shift_mul_of_reset hxh hr m' hi]
  ring

/-- Two high parts `m`, `m'` give proportional counts at the shifts `0` and `h`. -/
theorem sumRep_baseFive_cross_of_reset {k x h r : ℕ} (hxh : x + h < 5 ^ k)
    (hr : r ∈ ({3, 4} : Finset ℕ)) (m m' : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + h + 5 ^ (k + 1) * m') =
      sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + h + 5 ^ (k + 1) * m) *
        sumRep (digitFamily 5 {0, 1, 3}) (x + 5 ^ k * r + 5 ^ (k + 1) * m') := by
  simpa only [Nat.add_zero] using
    sumRep_baseFive_cross_shift_of_reset hxh hr m m' (Nat.zero_le h) (le_refl h)

end ErdosSwarm.Erdos28Windows
