import ErdosSwarm

/-! # Root-import checks for the gcd approximation of the aliquot ratio -/

namespace CheckAliquotRatio

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped Classical

example (M : ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ (s n : ℝ) / n - (s (M.gcd n) : ℝ) / M.gcd n :=
  sub_nonneg.mpr (aliquotRatio_gcd_le M hn)

example (X : ℕ) {M Y : ℕ} (hY : 0 < Y) (hM : ∀ d, 0 < d → d ≤ Y → d ∣ M) :
    ∑ n ∈ Ioc 0 X, ((s n : ℝ) / n - (s (M.gcd n) : ℝ) / M.gcd n) ≤ X / (Y : ℝ) :=
  sum_aliquotRatio_sub_gcd_le X hY hM

example (X : ℕ) {M Y : ℕ} (hY : 0 < Y) (hM : ∀ d, 0 < d → d ≤ Y → d ∣ M)
    {ε : ℝ} (hε : 0 < ε) :
    (((Ioc 0 X).filter (fun n => ε ≤ (s n : ℝ) / n - (s (M.gcd n) : ℝ) / M.gcd n)).card : ℝ)
      ≤ X / ((Y : ℝ) * ε) :=
  card_aliquotRatio_sub_gcd_ge_le X hY hM hε

example (M : ℕ) : (∑ n ∈ Ioc 0 0, (aliquotRatio n - aliquotRatio (M.gcd n))) = 0 := by
  simp

-- When Y exceeds X every positive input in the sum already divides M.
example {M X Y : ℕ} (hXY : X < Y) (hM : ∀ d, 0 < d → d ≤ Y → d ∣ M) :
    ∑ n ∈ Ioc 0 X, (aliquotRatio n - aliquotRatio (M.gcd n)) = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
  rw [Nat.gcd_eq_right_iff_dvd.mpr (hM n hpos (hle.trans hXY.le)), sub_self]

-- At M=Y=2 the losses at inputs 3 and 4 are 1/3 and 1/4.
private theorem small_values : s 1 = 0 ∧ s 2 = 1 ∧ s 3 = 1 ∧ s 4 = 3 := by decide +kernel

example : aliquotRatio 4 - aliquotRatio (Nat.gcd 2 4) = 1 / 4 := by
  obtain ⟨_, h2, _, h4⟩ := small_values
  norm_num [aliquotRatio, Nat.gcd, h2, h4]

example :
    ((Ioc 0 4).filter fun n => (1 / 4 : ℝ) ≤ aliquotRatio n - aliquotRatio (Nat.gcd 2 n)) =
      {3, 4} := by
  obtain ⟨h1, h2, h3, h4⟩ := small_values
  rw [show Ioc 0 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  norm_num [filter_insert, filter_singleton, aliquotRatio, h1, h2, h3, h4]

-- The partial density at cutoff 4 counts only the input 3.
example : {n : ℕ | 0 < n ∧ (1 / 4 : ℝ) ≤ aliquotRatio n - aliquotRatio (Nat.gcd 2 n)}.partialDensity
    Set.univ 4 = 1 / 4 := by
  obtain ⟨h1, h2, h3, _⟩ := small_values
  rw [partialDensity_eq_filter, show range 4 = ({0, 1, 2, 3} : Finset ℕ) by decide]
  norm_num [filter_insert, filter_singleton, aliquotRatio, h1, h2, h3]

example {ε : ℝ} (hε : 0 < ε) :
    ((⋂ k : ℕ, Set.range (s^[k])) ∩ {n : ℕ | Even n ∧ (1 + ε) * (n : ℝ) ≤ s n}).HasDensity 0 :=
  hasDensity_zero_persistentAliquotRange_inter_strongly_abundant hε

-- The boundary in the strongly abundant set includes n=12 at margin 1/3.
example : (12 : ℕ) ∈ {n : ℕ | Even n ∧ (1 + (1 / 3 : ℝ)) * n ≤ s n} := by
  exact ⟨by decide, by norm_num [Erdos955.s_twelve]⟩

#print axioms sigma_div_eq_sum_inv
#print axioms sum_reciprocal_divisors_Ioc_le
#print axioms partialDensity_finset_fibers
#print axioms aliquotRatio_sub_gcd_eq_sum
#print axioms aliquotRatio_gcd_le
#print axioms sum_aliquotRatio_sub_gcd_le
#print axioms card_aliquotRatio_sub_gcd_ge_le
#print axioms partialDensity_aliquotRatio_sub_gcd_ge_le
#print axioms hasDensity_zero_persistentAliquotRange_inter_strongly_abundant

end CheckAliquotRatio
