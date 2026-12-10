import ErdosSwarm.Erdos28DigitWindows

/-!
# Explicit digit windows for Erdős Problem 28

Two explicit digit sets feed the digit-block lift `feasible_digitBlock`.

* Radix `71`, digits `{0, 1, 3, 5, 7, 8, 17, 18, 23, 24, 32, 38, 43, 50, 51, 60}`: every
  `r < 71` is an ordinary sum of two digits, and each residue modulo `71` has at most `6`
  ordered digit pairs. Hence `Feasible 0 (6^k) (71^k - 1)` for every `k`.
* Radix `19`, digits `{0, 1, 3, 4, 8, 10, 14}`: every `r < 19` is an ordinary sum of two
  digits, and each residue modulo `19` has at most `4` ordered digit pairs. Hence
  `Feasible 0 (4^k) (19^k - 1)` for every `k`.

The kernel checks both digit tables by `decide +kernel`. The Boolean search results follow
from `search_iff`, so no exponential search is evaluated.

Since `71 > 36 = 6^2`, the windows grow faster than the square of their caps: for every `K`
there is a feasible window `[0, N]` at cap `B` with `N > K * B^2`
(`exists_feasible_gt_mul_sq`). The same holds for radix `19` at cap `4^k`, since `19 > 16`.
These are statements about finite windows with increasing caps; they say nothing about a
single infinite set with bounded representation counts.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset

/-- The radix-`71` digit set, with cyclic cap `6`. -/
def digits71 : Finset ℕ := {0, 1, 3, 5, 7, 8, 17, 18, 23, 24, 32, 38, 43, 50, 51, 60}

/-- The radix-`19` digit set, with cyclic cap `4`. -/
def digits19 : Finset ℕ := {0, 1, 3, 4, 8, 10, 14}

theorem digits71_subset : digits71 ⊆ range 71 := by decide +kernel

/-- Every `r < 71` is an ordinary sum of two radix-`71` digits. -/
theorem digits71_cover : ∀ r < 71, ∃ d ∈ digits71, ∃ e ∈ digits71, d + e = r := by
  decide +kernel

/-- Each residue modulo `71` has at most `6` ordered pairs of radix-`71` digits. -/
theorem digits71_cap : ∀ r < 71, (digitResiduePairs 71 digits71 r).card ≤ 6 := by
  decide +kernel

theorem digits19_subset : digits19 ⊆ range 19 := by decide +kernel

/-- Every `r < 19` is an ordinary sum of two radix-`19` digits. -/
theorem digits19_cover : ∀ r < 19, ∃ d ∈ digits19, ∃ e ∈ digits19, d + e = r := by
  decide +kernel

/-- Each residue modulo `19` has at most `4` ordered pairs of radix-`19` digits. -/
theorem digits19_cap : ∀ r < 19, (digitResiduePairs 19 digits19 r).card ≤ 4 := by
  decide +kernel

/-- Windows of length `71^k` at cap `6^k`. -/
theorem feasible_seventyone (k : ℕ) : Feasible 0 (6 ^ k) (71 ^ k - 1) :=
  feasible_digitBlock (by norm_num) digits71_subset digits71_cover digits71_cap k

/-- Windows of length `19^k` at cap `4^k`. -/
theorem feasible_nineteen (k : ℕ) : Feasible 0 (4 ^ k) (19 ^ k - 1) :=
  feasible_digitBlock (by norm_num) digits19_subset digits19_cover digits19_cap k

/-- The Boolean search accepts every radix-`71` window; this is proved, not evaluated. -/
theorem search_seventyone (k : ℕ) : search 0 (6 ^ k) (71 ^ k - 1) = true :=
  (search_iff _ _ _).mpr (feasible_seventyone k)

/-- The Boolean search accepts every radix-`19` window; this is proved, not evaluated. -/
theorem search_nineteen (k : ℕ) : search 0 (4 ^ k) (19 ^ k - 1) = true :=
  (search_iff _ _ _).mpr (feasible_nineteen k)

/-- Geometric growth: `K * 36^(2j) + 1 < 71^(2j)` once `3^j ≥ K + 2`. -/
private theorem seventyone_pow_gt (K : ℕ) :
    K * (6 ^ (2 * (K + 1))) ^ 2 < 71 ^ (2 * (K + 1)) - 1 := by
  set j := K + 1
  have h3 : K + 2 ≤ 3 ^ j := by
    have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := j)
    omega
  have hgrow : 3 ^ j * 1296 ^ j ≤ 71 ^ (2 * j) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  have hB : (6 ^ (2 * j)) ^ 2 = 1296 ^ j := by
    rw [← pow_mul, show 2 * j * 2 = 4 * j by ring, pow_mul]
    norm_num
  have hpos : 1 ≤ 1296 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hmul : (K + 2) * 1296 ^ j ≤ 3 ^ j * 1296 ^ j := Nat.mul_le_mul_right _ h3
  rw [hB]
  have : (K + 2) * 1296 ^ j = K * 1296 ^ j + 2 * 1296 ^ j := by ring
  omega

/-- Geometric growth at radix `19`: `K * 16^(5j) + 1 < 19^(5j)` once `2^j ≥ K + 2`. -/
private theorem nineteen_pow_gt (K : ℕ) :
    K * (4 ^ (5 * (K + 2))) ^ 2 < 19 ^ (5 * (K + 2)) - 1 := by
  set j := K + 2
  have h2 : K + 2 ≤ 2 ^ j := (Nat.lt_two_pow_self).le
  have hgrow : 2 ^ j * 16 ^ (5 * j) ≤ 19 ^ (5 * j) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  have hB : (4 ^ (5 * j)) ^ 2 = 16 ^ (5 * j) := by
    rw [← pow_mul, show 5 * j * 2 = 2 * (5 * j) by ring, pow_mul]
    norm_num
  have hpos : 1 ≤ 16 ^ (5 * j) := Nat.one_le_pow _ _ (by norm_num)
  have hmul : (K + 2) * 16 ^ (5 * j) ≤ 2 ^ j * 16 ^ (5 * j) := Nat.mul_le_mul_right _ h2
  rw [hB]
  have : (K + 2) * 16 ^ (5 * j) = K * 16 ^ (5 * j) + 2 * 16 ^ (5 * j) := by ring
  omega

/-- For every `K`, some feasible window `[0, N]` at cap `B` has `N > K * B^2`. -/
theorem exists_feasible_gt_mul_sq (K : ℕ) : ∃ B N : ℕ, K * B ^ 2 < N ∧ Feasible 0 B N :=
  ⟨_, _, seventyone_pow_gt K, feasible_seventyone _⟩

/-- The same superquadratic growth from the radix-`19` family at caps `4^k`. -/
theorem exists_feasible_four_pow_gt_mul_sq (K : ℕ) :
    ∃ k N : ℕ, K * (4 ^ k) ^ 2 < N ∧ Feasible 0 (4 ^ k) N :=
  ⟨_, _, nineteen_pow_gt K, feasible_nineteen _⟩

end ErdosSwarm.Erdos28Windows
