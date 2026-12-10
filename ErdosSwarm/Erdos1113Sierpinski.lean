import Mathlib
import FormalConjectures.ErdosProblems.«1113»

/-!
# Erdős #1113: there are infinitely many Sierpiński numbers

FC `Erdos1113.erdos_1113.variants.infinitely_many_sierpinski` (Sierpiński 1960): the set of odd
`k` such that `k * 2 ^ n + 1` is composite for every `n` is infinite.

We use Selfridge's covering set `P = {3, 5, 7, 13, 19, 37, 73}` for `78557`. The orders of `2`
modulo these primes are `2, 4, 3, 12, 18, 36, 9`, all dividing `36`. So `2 ^ 36 ≡ 1 (mod p)`
for each `p ∈ P`, and for every `r < 36` some `p ∈ P` divides `78557 * 2 ^ r + 1` (a finite
check). Let `M = 2 * 3 * 5 * 7 * 13 * 19 * 37 * 73`. Every `k = 78557 + M * j` is odd and
`k ≡ 78557 (mod p)` for each `p ∈ P`. So `k * 2 ^ n + 1 ≡ 78557 * 2 ^ (n % 36) + 1 (mod p)`, some
`p ∈ P` divides it, and it is `> 73 ≥ p`, so it is composite. The map `j ↦ 78557 + M * j` is
injective.
-/

namespace ErdosSwarm.Erdos1113

/-- Selfridge's covering set for `78557`. -/
def coverSet : List ℕ := [3, 5, 7, 13, 19, 37, 73]

/-- The step `M = 2 * 3 * 5 * 7 * 13 * 19 * 37 * 73` of the arithmetic progression. -/
def step : ℕ := 2 * 3 * 5 * 7 * 13 * 19 * 37 * 73

/-- The finite check: for every residue `r < 36`, some prime of the covering set divides
`78557 * 2 ^ r + 1`. -/
theorem cover_residue : ∀ r, r < 36 → ∃ p ∈ coverSet, p ∣ 78557 * 2 ^ r + 1 := by
  unfold coverSet
  decide

theorem two_pow_36_modEq {p : ℕ} (hp : p ∈ coverSet) : 2 ^ 36 ≡ 1 [MOD p] := by
  unfold coverSet at hp
  fin_cases hp <;> decide

theorem dvd_step {p : ℕ} (hp : p ∈ coverSet) : p ∣ step := by
  unfold coverSet at hp
  unfold step
  fin_cases hp <;> norm_num

theorem le_73 {p : ℕ} (hp : p ∈ coverSet) : 1 < p ∧ p ≤ 73 := by
  unfold coverSet at hp
  fin_cases hp <;> norm_num

/-- Every `k ≡ 78557 (mod p)` for all `p` in the covering set has `p ∣ k * 2 ^ n + 1` for some
such `p`. -/
theorem exists_cover_dvd (k n : ℕ) (hk : ∀ p ∈ coverSet, k ≡ 78557 [MOD p]) :
    ∃ p ∈ coverSet, p ∣ k * 2 ^ n + 1 := by
  obtain ⟨p, hp, hdvd⟩ := cover_residue (n % 36) (Nat.mod_lt _ (by norm_num))
  refine ⟨p, hp, ?_⟩
  have e2 : 2 ^ n ≡ 2 ^ (n % 36) [MOD p] := by
    conv_lhs => rw [← Nat.div_add_mod n 36, pow_add, pow_mul]
    calc (2 ^ 36) ^ (n / 36) * 2 ^ (n % 36)
        ≡ 1 ^ (n / 36) * 2 ^ (n % 36) [MOD p] :=
          Nat.ModEq.mul_right _ ((two_pow_36_modEq hp).pow _)
      _ = 2 ^ (n % 36) := by rw [one_pow, one_mul]
  have e3 : k * 2 ^ n + 1 ≡ 78557 * 2 ^ (n % 36) + 1 [MOD p] :=
    ((hk p hp).mul e2).add_right 1
  exact (Nat.modEq_zero_iff_dvd).mp (e3.trans ((Nat.modEq_zero_iff_dvd).mpr hdvd))

/-- **Sierpiński numbers in a progression.** Every `78557 + M * j` is a Sierpiński number. -/
theorem isSierpinskiNumber_add_mul (j : ℕ) : (78557 + step * j).IsSierpinskiNumber := by
  have hk : ∀ p ∈ coverSet, 78557 + step * j ≡ 78557 [MOD p] := fun p hp => by
    have h0 : step * j ≡ 0 [MOD p] :=
      (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_right (dvd_step hp) j)
    simpa using (Nat.ModEq.refl 78557).add h0
  refine ⟨?_, fun n => ?_⟩
  · unfold step
    omega
  · have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hbig : 78557 ≤ (78557 + step * j) * 2 ^ n :=
      (Nat.le_add_right 78557 (step * j)).trans (Nat.le_mul_of_pos_right _ hpow)
    refine ⟨by omega, fun hprime => ?_⟩
    obtain ⟨p, hp, hdvd⟩ := exists_cover_dvd (78557 + step * j) n hk
    obtain ⟨h1, h73⟩ := le_73 hp
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h <;> omega

/-- FC `erdos_1113.variants.infinitely_many_sierpinski`: there are infinitely many Sierpiński
numbers. -/
theorem infinitely_many_sierpinski : Set.Infinite {k : ℕ | k.IsSierpinskiNumber} := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 78557 + step * j) ?_
    isSierpinskiNumber_add_mul
  intro a b h
  have hs : 0 < step := by unfold step; norm_num
  simp only at h
  exact Nat.eq_of_mul_eq_mul_left hs (by omega)

end ErdosSwarm.Erdos1113
