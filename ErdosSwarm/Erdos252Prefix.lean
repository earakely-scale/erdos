import ErdosSwarm.Erdos252Tail
import FormalConjectures.ErdosProblems.«252»
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite prefixes of the factorial tail in Erdős #252

For `p ≥ k ≥ 2`, the first `k` terms of the scaled tail determine it to within
`(7/4) * 2^k / (p-1)`. Thus a fixed gap to the adjacent integers at arbitrarily
large cutoffs can be checked using only the divisors of `p, …, p+k-1`.
-/

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma

/-- The term at offset `j` in the factorial tail scaled by `(p-1)!`. -/
noncomputable def sigmaTailTerm (k p j : ℕ) : ℝ :=
  (σ k (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ)

/-- The first `k` terms of the scaled tail for `σ k`, starting at `p`. -/
noncomputable def sigmaTailPrefix (k p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, sigmaTailTerm k p j

/-- The divisor-square estimate also bounds every higher divisor-power sum. -/
theorem sigma_le_seven_fourths_mul_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (σ k n : ℝ) ≤ 7 / 4 * (n : ℝ) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : σ (2 + r) n ≤ n ^ r * σ 2 n := by
    simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, pow_add]
    apply Finset.sum_le_sum
    intro d hd
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.divisor_le hd) r)
  calc
    (σ (2 + r) n : ℝ) ≤ (n : ℝ) ^ r * (σ 2 n : ℝ) := by exact_mod_cast h
    _ ≤ (n : ℝ) ^ r * (7 / 4 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (sigma_two_le n) (by positivity)
    _ = _ := by rw [pow_add]; ring

-- The first i+1 factorial factors supply the geometric decay. The remaining k
-- factors absorb (p+i+k)^k at a cost of at most 2^k.
private theorem pow_mul_factorial_le {k p : ℕ} (hp : 0 < p) (hkp : k ≤ p) (i : ℕ) :
    (p + (i + k)) ^ k * (p - 1)! * p ^ (i + 1) ≤ 2 ^ k * (p + (i + k))! := by
  have hfirst := Nat.factorial_mul_pow_le_factorial (m := p - 1) (n := i + 1)
  rw [show p - 1 + 1 = p by omega, show p - 1 + (i + 1) = p + i by omega] at hfirst
  calc
    (p + (i + k)) ^ k * (p - 1)! * p ^ (i + 1) =
        (p + (i + k)) ^ k * ((p - 1)! * p ^ (i + 1)) := by ac_rfl
    _ ≤ (2 * (p + i + 1)) ^ k * (p + i)! :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) hfirst
    _ = 2 ^ k * ((p + i)! * (p + i + 1) ^ k) := by rw [mul_pow]; ac_rfl
    _ ≤ 2 ^ k * (p + (i + k))! := by
      simpa only [Nat.add_assoc] using Nat.mul_le_mul_left (2 ^ k)
        (Nat.factorial_mul_pow_le_factorial (m := p + i) (n := k))

private theorem sigmaTailTerm_le_geometric {k p : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) (i : ℕ) :
    sigmaTailTerm k p (i + k) ≤
      (7 / 4 * 2 ^ k / (p : ℝ)) * (1 / (p : ℝ)) ^ i := by
  have hp : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  let n := p + (i + k)
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hpow : (n : ℝ) ^ k * ((p - 1)! : ℝ) / (n ! : ℝ) ≤ 2 ^ k / (p : ℝ) ^ (i + 1) := by
    apply (div_le_div_iff₀ hfac (pow_pos hpr _)).mpr
    exact_mod_cast pow_mul_factorial_le hp hkp i
  calc
    sigmaTailTerm k p (i + k) ≤ (7 / 4 * (n : ℝ) ^ k) * ((p - 1)! : ℝ) / (n ! : ℝ) := by
      apply div_le_div_of_nonneg_right _ hfac.le
      exact mul_le_mul_of_nonneg_right (sigma_le_seven_fourths_mul_pow hk n) (by positivity)
    _ = 7 / 4 * ((n : ℝ) ^ k * ((p - 1)! : ℝ) / (n ! : ℝ)) := by ring
    _ ≤ 7 / 4 * (2 ^ k / (p : ℝ) ^ (i + 1)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by rw [pow_succ, div_pow, one_pow]; field_simp

/-- The error after the first `k` terms is nonnegative and at most `(7/4)·2^k/(p-1)`. -/
theorem sigma_tail_sub_prefix_bounds {k p : ℕ} (hk : 2 ≤ k) (hkp : k ≤ p) :
    0 ≤ (∑' j, sigmaTailTerm k p j) - sigmaTailPrefix k p ∧
    (∑' j, sigmaTailTerm k p j) - sigmaTailPrefix k p ≤ 7 / 4 * 2 ^ k / ((p : ℝ) - 1) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hr : 1 / (p : ℝ) < 1 := (div_lt_iff₀ hp0).mpr (by simpa using hp)
  have hg := (summable_geometric_of_lt_one (by positivity) hr).mul_left
    (7 / 4 * 2 ^ k / (p : ℝ))
  have hn (j : ℕ) : 0 ≤ sigmaTailTerm k p j := by unfold sigmaTailTerm; positivity
  have hs : Summable (fun i => sigmaTailTerm k p (i + k)) :=
    Summable.of_nonneg_of_le (fun i => hn (i + k)) (sigmaTailTerm_le_geometric hk hkp) hg
  have hsplit := ((summable_nat_add_iff k).mp hs).sum_add_tsum_nat_add k
  change sigmaTailPrefix k p + _ = _ at hsplit
  have heq : (∑' j, sigmaTailTerm k p j) - sigmaTailPrefix k p =
      ∑' i, sigmaTailTerm k p (i + k) := by linarith only [hsplit]
  rw [heq]
  refine ⟨tsum_nonneg fun i => hn (i + k), ?_⟩
  calc
    (∑' i, sigmaTailTerm k p (i + k)) ≤
        ∑' i : ℕ, (7 / 4 * 2 ^ k / (p : ℝ)) * (1 / (p : ℝ)) ^ i :=
      hs.tsum_le_tsum (sigmaTailTerm_le_geometric hk hkp) hg
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
      field_simp [ne_of_gt (sub_pos.mpr hp), ne_of_gt hp0]

/-- A fixed gap between the finite prefix and its adjacent integers at arbitrarily
large cutoffs implies irrationality of the Formal Conjectures sum. -/
theorem irrational_of_sigma_prefix_between {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hprefix : ∀ N : ℕ, ∃ p ≥ N, ∃ m : ℤ,
      (m : ℝ) + ε ≤ sigmaTailPrefix k p ∧ sigmaTailPrefix k p ≤ (m : ℝ) + 1 - ε) :
    Irrational (_root_.Erdos252.erdos_252_sum k) := by
  apply irrational_of_tail_between (fun n => σ k n) (summable_sigma_div_factorial k)
  intro N
  obtain ⟨M, hM⟩ := exists_nat_gt (7 / 4 * (2 : ℝ) ^ k / ε + 1)
  obtain ⟨p, hp, m, hlo, hhi⟩ := hprefix (max (max N k) (M + 2))
  have hkp : k ≤ p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hMp : (M : ℝ) ≤ p := by exact_mod_cast (show M ≤ p by omega)
  have hlt : 7 / 4 * (2 : ℝ) ^ k / ε < (p : ℝ) - 1 := by linarith
  have herror : 7 / 4 * (2 : ℝ) ^ k / ((p : ℝ) - 1) < ε := by
    apply (div_lt_iff₀ (sub_pos.mpr hp1)).mpr
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hlt
  obtain ⟨hlo', hhi'⟩ := sigma_tail_sub_prefix_bounds hk hkp
  refine ⟨p, by omega, m, ?_, ?_⟩
  · change (m : ℝ) < ∑' j, sigmaTailTerm k p j
    linarith
  · change (∑' j, sigmaTailTerm k p j) < (m : ℝ) + 1
    linarith

end ErdosSwarm.Erdos252
