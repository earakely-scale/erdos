import FormalConjectures.ErdosProblems.«311»

/-!
# Erdős #311: the trivial lower bound `δ(N) ≥ 1/[1,…,N]`

Every `1 - ∑_{n ∈ A} 1/n` with `A ⊆ {1,…,N}` is an integer divided by `L = [1,…,N]`,
so a non-zero absolute value of it is at least `1/L`.
-/

namespace ErdosSwarm.Erdos311

open Finset

/-- `1 - ∑_{n ∈ A} 1/n` is an integer multiple of `1/L`, where `L = lcm(1..N)`. -/
lemma one_sub_sum_eq_int_div (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    ∃ m : ℤ, 1 - ∑ n ∈ A, (1 : ℝ) / n = m / (((Icc 1 N).lcm id : ℕ) : ℝ) := by
  set L : ℕ := (Icc 1 N).lcm id with hL
  have hLpos : (L : ℝ) ≠ 0 := by
    have : L ≠ 0 := by
      rw [hL, Ne, Finset.lcm_eq_zero_iff]
      simp
    exact_mod_cast this
  refine ⟨(L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ), ?_⟩
  rw [eq_div_iff hLpos]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum]
  rw [sub_mul, one_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := hA hn
  have hn0 : n ≠ 0 := by
    simp only [mem_Icc] at hn'; omega
  have hdvd : n ∣ L := by
    rw [hL]; exact Finset.dvd_lcm (f := id) hn'
  rw [Nat.cast_div hdvd (by exact_mod_cast hn0)]
  field_simp

theorem delta_ge_inv_lcm (N : ℕ) :
    1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ Erdos311.delta N := by
  set L : ℕ := (Icc 1 N).lcm id with hL
  have hLpos : (0 : ℝ) < L := by
    have : L ≠ 0 := by
      rw [hL, Ne, Finset.lcm_eq_zero_iff]
      simp
    exact_mod_cast Nat.pos_of_ne_zero this
  unfold Erdos311.delta
  refine le_csInf ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩ ?_
  rintro x ⟨hx, A, hA, rfl⟩
  obtain ⟨m, hm⟩ := one_sub_sum_eq_int_div N A hA
  rw [hm, abs_div, abs_of_pos hLpos]
  rw [hm, abs_div, abs_of_pos hLpos] at hx
  have hm0 : m ≠ 0 := by
    rintro rfl; simp at hx
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm0
  exact div_le_div_of_nonneg_right h1 hLpos.le

end ErdosSwarm.Erdos311
