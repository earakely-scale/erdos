import Mathlib
import FormalConjectures.ErdosProblems.«413»

/-!
# Erdős #413: `99840` is the largest `Ω`-barrier below `10 ^ 5`

FC `Erdos413.erdos_413.variants.bigOmega_largest_barrier_lt_100k` (Selfridge's computation):
`IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840`, where `n` is a barrier for
`f` if `m + f m ≤ n` for every `m < n`.

* `99840` is a barrier. Since `2 ^ Ω m ≤ m` for `m ≠ 0` and `m < 2 ^ 17`, every `m < 99840` has
  `Ω m ≤ 16`, so only the fifteen `m` with `99825 ≤ m < 99840` need a check. Their `Ω` values are
  computed by Mathlib's `Nat.primeFactorsList_ofNat` simproc.
* No `n` with `99840 < n < 10 ^ 5` is a barrier. A chain of 47 witnesses `m` (starting at
  `99840 = 2 ^ 9 · 3 · 5 · 13`, `Ω = 12`) has intervals `(m, m + Ω m)` that cover `(99840, 10 ^ 5)`.
  Each `n` in such an interval has `m < n < m + Ω m`.
-/

open ArithmeticFunction Erdos413
open scoped Omega

namespace ErdosSwarm.Erdos413

/-- `2 ^ Ω m ≤ m` for `m ≠ 0`: every prime factor is at least `2`. -/
theorem two_pow_cardFactors_le {m : ℕ} (hm : m ≠ 0) : 2 ^ Ω m ≤ m := by
  rw [cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hm]
  exact List.pow_card_le_prod _ _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le

/-- `Ω m ≤ 16` for `m < 2 ^ 17`. -/
theorem cardFactors_le_sixteen {m : ℕ} (hm : m < 2 ^ 17) : Ω m ≤ 16 := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp
  by_contra! h
  have h1 : 2 ^ 17 ≤ 2 ^ Ω m := Nat.pow_le_pow_right (by norm_num) h
  have h2 := two_pow_cardFactors_le h0.ne'
  omega

/-- `m + Ω m ≤ 99840` for every `m < 99840`. -/
theorem add_cardFactors_le {m : ℕ} (hm : m < 99840) : m + Ω m ≤ 99840 := by
  by_cases hlo : m < 99825
  · have := cardFactors_le_sixteen (m := m) (by omega)
    omega
  have hw : Ω m ≤ 99840 - m := by
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < 15 ∧ m = 99825 + k := ⟨m - 99825, by omega, by omega⟩
    interval_cases k <;> simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  omega

/-- The chain of witnesses: for `99840 < n < 10 ^ 5` some `m < n` has `n < m + Ω m`. -/
theorem exists_lt_add_cardFactors {n : ℕ} (h1 : 99840 < n) (h2 : n < 10 ^ 5) :
    ∃ m < n, n < m + Ω m := by
  have h99840 : Ω 99840 = 12 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99850 : Ω 99850 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99852 : Ω 99852 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99856 : Ω 99856 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99860 : Ω 99860 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99862 : Ω 99862 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99864 : Ω 99864 = 7 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99870 : Ω 99870 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99873 : Ω 99873 = 7 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99879 : Ω 99879 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99882 : Ω 99882 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99885 : Ω 99885 = 3 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99887 : Ω 99887 = 2 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99888 : Ω 99888 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99892 : Ω 99892 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99896 : Ω 99896 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99897 : Ω 99897 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99900 : Ω 99900 = 8 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99904 : Ω 99904 = 8 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99910 : Ω 99910 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99912 : Ω 99912 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99916 : Ω 99916 = 3 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99918 : Ω 99918 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99920 : Ω 99920 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99924 : Ω 99924 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99928 : Ω 99928 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99930 : Ω 99930 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99932 : Ω 99932 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99936 : Ω 99936 = 8 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99940 : Ω 99940 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99944 : Ω 99944 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99948 : Ω 99948 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99950 : Ω 99950 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99952 : Ω 99952 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99954 : Ω 99954 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99958 : Ω 99958 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99960 : Ω 99960 = 8 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99966 : Ω 99966 = 3 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99968 : Ω 99968 = 9 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99975 : Ω 99975 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99978 : Ω 99978 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99981 : Ω 99981 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99984 : Ω 99984 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99988 : Ω 99988 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99990 : Ω 99990 = 6 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99994 : Ω 99994 = 4 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  have h99996 : Ω 99996 = 5 := by simp [cardFactors_apply, Nat.primeFactorsList_ofNat]
  norm_num at h2
  have hcases : (99840 < n ∧ n < 99852) ∨
      (99850 < n ∧ n < 99854) ∨
      (99852 < n ∧ n < 99857) ∨
      (99856 < n ∧ n < 99862) ∨
      (99860 < n ∧ n < 99864) ∨
      (99862 < n ∧ n < 99866) ∨
      (99864 < n ∧ n < 99871) ∨
      (99870 < n ∧ n < 99874) ∨
      (99873 < n ∧ n < 99880) ∨
      (99879 < n ∧ n < 99883) ∨
      (99882 < n ∧ n < 99887) ∨
      (99885 < n ∧ n < 99888) ∨
      (99887 < n ∧ n < 99889) ∨
      (99888 < n ∧ n < 99894) ∨
      (99892 < n ∧ n < 99897) ∨
      (99896 < n ∧ n < 99900) ∨
      (99897 < n ∧ n < 99901) ∨
      (99900 < n ∧ n < 99908) ∨
      (99904 < n ∧ n < 99912) ∨
      (99910 < n ∧ n < 99914) ∨
      (99912 < n ∧ n < 99918) ∨
      (99916 < n ∧ n < 99919) ∨
      (99918 < n ∧ n < 99924) ∨
      (99920 < n ∧ n < 99926) ∨
      (99924 < n ∧ n < 99929) ∨
      (99928 < n ∧ n < 99932) ∨
      (99930 < n ∧ n < 99934) ∨
      (99932 < n ∧ n < 99937) ∨
      (99936 < n ∧ n < 99944) ∨
      (99940 < n ∧ n < 99945) ∨
      (99944 < n ∧ n < 99950) ∨
      (99948 < n ∧ n < 99952) ∨
      (99950 < n ∧ n < 99954) ∨
      (99952 < n ∧ n < 99957) ∨
      (99954 < n ∧ n < 99960) ∨
      (99958 < n ∧ n < 99962) ∨
      (99960 < n ∧ n < 99968) ∨
      (99966 < n ∧ n < 99969) ∨
      (99968 < n ∧ n < 99977) ∨
      (99975 < n ∧ n < 99980) ∨
      (99978 < n ∧ n < 99982) ∨
      (99981 < n ∧ n < 99987) ∨
      (99984 < n ∧ n < 99990) ∨
      (99988 < n ∧ n < 99992) ∨
      (99990 < n ∧ n < 99996) ∨
      (99994 < n ∧ n < 99998) ∨
      (99996 < n ∧ n < 100001) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨99840, h.1, by rw [h99840]; omega⟩
  · exact ⟨99850, h.1, by rw [h99850]; omega⟩
  · exact ⟨99852, h.1, by rw [h99852]; omega⟩
  · exact ⟨99856, h.1, by rw [h99856]; omega⟩
  · exact ⟨99860, h.1, by rw [h99860]; omega⟩
  · exact ⟨99862, h.1, by rw [h99862]; omega⟩
  · exact ⟨99864, h.1, by rw [h99864]; omega⟩
  · exact ⟨99870, h.1, by rw [h99870]; omega⟩
  · exact ⟨99873, h.1, by rw [h99873]; omega⟩
  · exact ⟨99879, h.1, by rw [h99879]; omega⟩
  · exact ⟨99882, h.1, by rw [h99882]; omega⟩
  · exact ⟨99885, h.1, by rw [h99885]; omega⟩
  · exact ⟨99887, h.1, by rw [h99887]; omega⟩
  · exact ⟨99888, h.1, by rw [h99888]; omega⟩
  · exact ⟨99892, h.1, by rw [h99892]; omega⟩
  · exact ⟨99896, h.1, by rw [h99896]; omega⟩
  · exact ⟨99897, h.1, by rw [h99897]; omega⟩
  · exact ⟨99900, h.1, by rw [h99900]; omega⟩
  · exact ⟨99904, h.1, by rw [h99904]; omega⟩
  · exact ⟨99910, h.1, by rw [h99910]; omega⟩
  · exact ⟨99912, h.1, by rw [h99912]; omega⟩
  · exact ⟨99916, h.1, by rw [h99916]; omega⟩
  · exact ⟨99918, h.1, by rw [h99918]; omega⟩
  · exact ⟨99920, h.1, by rw [h99920]; omega⟩
  · exact ⟨99924, h.1, by rw [h99924]; omega⟩
  · exact ⟨99928, h.1, by rw [h99928]; omega⟩
  · exact ⟨99930, h.1, by rw [h99930]; omega⟩
  · exact ⟨99932, h.1, by rw [h99932]; omega⟩
  · exact ⟨99936, h.1, by rw [h99936]; omega⟩
  · exact ⟨99940, h.1, by rw [h99940]; omega⟩
  · exact ⟨99944, h.1, by rw [h99944]; omega⟩
  · exact ⟨99948, h.1, by rw [h99948]; omega⟩
  · exact ⟨99950, h.1, by rw [h99950]; omega⟩
  · exact ⟨99952, h.1, by rw [h99952]; omega⟩
  · exact ⟨99954, h.1, by rw [h99954]; omega⟩
  · exact ⟨99958, h.1, by rw [h99958]; omega⟩
  · exact ⟨99960, h.1, by rw [h99960]; omega⟩
  · exact ⟨99966, h.1, by rw [h99966]; omega⟩
  · exact ⟨99968, h.1, by rw [h99968]; omega⟩
  · exact ⟨99975, h.1, by rw [h99975]; omega⟩
  · exact ⟨99978, h.1, by rw [h99978]; omega⟩
  · exact ⟨99981, h.1, by rw [h99981]; omega⟩
  · exact ⟨99984, h.1, by rw [h99984]; omega⟩
  · exact ⟨99988, h.1, by rw [h99988]; omega⟩
  · exact ⟨99990, h.1, by rw [h99990]; omega⟩
  · exact ⟨99994, h.1, by rw [h99994]; omega⟩
  · exact ⟨99996, h.1, by rw [h99996]; omega⟩

/-- FC `erdos_413.variants.bigOmega_largest_barrier_lt_100k`. -/
theorem bigOmega_largest_barrier_lt_100k :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, fun n ⟨hn, hb⟩ => ?_⟩
  · show (m : ℝ) + (Ω m : ℝ) ≤ ((99840 : ℕ) : ℝ)
    exact_mod_cast add_cardFactors_le hm
  · by_contra! h
    obtain ⟨m, hmn, hnm⟩ := exists_lt_add_cardFactors h hn
    have hle : (m : ℝ) + (Ω m : ℝ) ≤ n := hb m hmn
    have : m + Ω m ≤ n := by exact_mod_cast hle
    omega

end ErdosSwarm.Erdos413
