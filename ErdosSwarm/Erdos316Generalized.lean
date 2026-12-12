import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-!
# A partition bound for Erdős problem 316

If all denominators divide a positive integer `N`, every part's reciprocal sum is
an integer multiple of `1/N`. A part with sum below one can therefore contribute
at most `1 - 1/N`. Sándor's divisors of 120 give the case of two parts.

The example is attributed to Csaba Sándor, *On a problem of Erdős* (1997), in
`FormalConjectures.ErdosProblems.«316»`.
-/

namespace ErdosSwarm.Erdos316

open Finset

/-- If the total exceeds `n - n/N`, one of at most `n` parts has reciprocal sum at least one. -/
theorem exists_part_one_le {A : Finset ℕ} {N n : ℕ} (hN : 0 < N) (h0 : 0 ∉ A)
    (hdiv : ∀ k ∈ A, k ∣ N) (htotal : (n : ℚ) - n / N < ∑ k ∈ A, (1 / k : ℚ))
    (P : Finpartition A) (hcard : P.parts.card ≤ n) :
    ∃ p ∈ P.parts, 1 ≤ ∑ k ∈ p, (1 / k : ℚ) := by
  by_contra! hparts
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hbound (p : Finset ℕ) (hp : p ∈ P.parts) : ∑ k ∈ p, (1 / k : ℚ) ≤ 1 - 1 / N := by
    let m := ∑ k ∈ p, N / k
    have hscale : (∑ k ∈ p, (1 / k : ℚ)) * N = m := by
      rw [sum_mul, Nat.cast_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkA := P.subset hp hk
      have hk0 : k ≠ 0 := fun heq => h0 (heq ▸ hkA)
      rw [Nat.cast_div (hdiv k hkA) (by exact_mod_cast hk0)]
      ring
    have hmQ : (m : ℚ) < N := by
      rw [← hscale]
      simpa only [one_mul] using mul_lt_mul_of_pos_right (hparts p hp) hNq
    have hm : m + 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hmQ)
    apply (mul_le_mul_iff_of_pos_right hNq).mp
    rw [hscale, sub_mul, one_mul, div_mul_cancel₀ _ hNq.ne']
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hm)
  have hnonneg : 0 ≤ 1 - (1 : ℚ) / N :=
    sub_nonneg.mpr ((div_le_one hNq).mpr (by exact_mod_cast Nat.succ_le_of_lt hN))
  apply (not_le_of_gt htotal)
  calc
    _ = ∑ k ∈ P.parts.biUnion id, (1 / k : ℚ) := by rw [P.biUnion_parts]
    _ = ∑ p ∈ P.parts, ∑ k ∈ p, (1 / k : ℚ) := sum_biUnion P.disjoint
    _ ≤ ∑ _p ∈ P.parts, (1 - (1 : ℚ) / N) := sum_le_sum hbound
    _ = (P.parts.card : ℚ) * (1 - 1 / N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℚ) * (1 - 1 / N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg
    _ = n - n / N := by ring

/-- Sándor's divisors of 120 give a counterexample for partitions into at most two parts. -/
theorem generalized_two : ∃ A : Finset ℕ,
    A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ ∑ k ∈ A, (1 / k : ℚ) < 2 ∧ ∀ P : Finpartition A,
    P.parts.card ≤ 2 → ∃ p ∈ P.parts, 1 ≤ ∑ n ∈ p, (1 / n : ℚ) := by
  let A : Finset ℕ := {2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60}
  have hsum : ∑ k ∈ A, (1 / k : ℚ) = 239 / 120 := by decide +kernel
  refine ⟨A, ⟨2, by decide⟩, by decide, by decide, ?_, ?_⟩
  · rw [hsum]
    norm_num
  · intro P hcard
    apply exists_part_one_le (N := 120) (by decide) (by decide) (by decide) ?_ P hcard
    rw [hsum]
    norm_num

end ErdosSwarm.Erdos316
