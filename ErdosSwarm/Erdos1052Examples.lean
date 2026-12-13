import ErdosSwarm.Erdos1052Unitary

/-!
# Erdős Problem 1052: the FC test values `87360` and `146361946186458562560000`

FC's `isUnitaryPerfect_87360` has a `stop` proof ("too slow") and
`isUnitaryPerfect_146361946186458562560000` is unproved. Both follow from `σ*(n) = 2n`
(`isUnitaryPerfect_of_usigma`, via `usigma_eq_sum_add`), and `σ*` is computed by splitting off one
full prime power at a time with `usigma_prime_pow_mul`: `σ*(p ^ k m) = (1 + p ^ k) σ*(m)` for
`p ∤ m`. No divisors are enumerated.

* `87360 = 2 ^ 6 · 3 · 5 · 7 · 13` and `(1 + 2 ^ 6) · 4 · 6 · 8 · 14 = 174720 = 2 · 87360`.
* `146361946186458562560000 = 2 ^ 18 · 3 · 5 ^ 4 · 7 · 11 · 13 · 19 · 37 · 79 · 109 · 157 · 313`
  and `(1 + 2 ^ 18) · 4 · (1 + 5 ^ 4) · 8 · 12 · 14 · 20 · 38 · 80 · 110 · 158 · 314` is twice it.
-/

namespace ErdosSwarm.Erdos1052

open _root_.Erdos1052

/-- A number with `σ*(n) = 2n` is unitary perfect (the converse direction of the definition). -/
theorem isUnitaryPerfect_of_usigma {n : ℕ} (hn : 0 < n) (h : usigma n = 2 * n) :
    IsUnitaryPerfect n := by
  refine ⟨?_, hn⟩
  have := usigma_eq_sum_add hn
  omega

/-- `usigma_prime_pow_mul` with the numerals `q = p ^ k` and `n = q * m` named, for rewriting. -/
theorem usigma_split {n p k q m : ℕ} (hp : p.Prime) (hk : 0 < k) (hq : p ^ k = q)
    (hpm : ¬ p ∣ m) (hm : m ≠ 0) (hn : q * m = n) : usigma n = (1 + q) * usigma m := by
  subst hq hn
  exact usigma_prime_pow_mul hp hk hpm hm

/-- `σ*(87360) = 2 · 87360`, peeling off `2 ^ 6, 3, 5, 7, 13`. -/
theorem usigma_87360 : usigma 87360 = 2 * 87360 := by
  rw [usigma_split (p := 2) (k := 6) (q := 64) (m := 1365) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 3) (k := 1) (q := 3) (m := 455) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 5) (k := 1) (q := 5) (m := 91) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 7) (k := 1) (q := 7) (m := 13) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 13) (k := 1) (q := 13) (m := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), usigma_one]

/-- `σ*(146361946186458562560000) = 2 · 146361946186458562560000`, peeling off
`2 ^ 18, 3, 5 ^ 4, 7, 11, 13, 19, 37, 79, 109, 157, 313`. -/
theorem usigma_146361946186458562560000 :
    usigma 146361946186458562560000 = 2 * 146361946186458562560000 := by
  rw [usigma_split (p := 2) (k := 18) (q := 262144) (m := 558326515909036875)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 3) (k := 1) (q := 3) (m := 186108838636345625)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 5) (k := 4) (q := 625) (m := 297774141818153)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 7) (k := 1) (q := 7) (m := 42539163116879)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 11) (k := 1) (q := 11) (m := 3867196646989)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 13) (k := 1) (q := 13) (m := 297476665153)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 19) (k := 1) (q := 19) (m := 15656666587)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 37) (k := 1) (q := 37) (m := 423153151)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 79) (k := 1) (q := 79) (m := 5356369)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 109) (k := 1) (q := 109) (m := 49141)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 157) (k := 1) (q := 157) (m := 313)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_split (p := 313) (k := 1) (q := 313) (m := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    usigma_one]

/-- FC's `isUnitaryPerfect_87360` (a `stop` proof upstream). -/
theorem isUnitaryPerfect_87360_fc : type_of% @_root_.Erdos1052.isUnitaryPerfect_87360 :=
  isUnitaryPerfect_of_usigma (by norm_num) usigma_87360

/-- FC's `isUnitaryPerfect_146361946186458562560000` (unproved upstream). -/
theorem isUnitaryPerfect_146361946186458562560000_fc :
    type_of% @_root_.Erdos1052.isUnitaryPerfect_146361946186458562560000 :=
  isUnitaryPerfect_of_usigma (by norm_num) usigma_146361946186458562560000

end ErdosSwarm.Erdos1052
