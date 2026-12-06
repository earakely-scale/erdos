import ErdosSwarm

/-! # Root-import checks for short aliquot-ratio intervals -/

namespace CheckAliquotRatioIntervals

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped Classical

example {Q d e : ℕ} (hQ : Squarefree Q) (hodd : Odd Q) (hd : d ∣ Q) (he : e ∣ Q)
    (hne : d ≠ e) : 1 / (Q : ℝ) ≤ |(s d : ℝ) / d - (s e : ℝ) / e| :=
  one_div_le_abs_sub_aliquotRatio_of_dvd hQ hodd hd he hne

example {D Q : ℕ} (hD : 0 < D) (hQ : Squarefree Q) (hodd : Odd Q) (hc : D.Coprime Q)
    {u v : ℝ} (hw : v - u < 1 / (Q : ℝ)) :
    ((range (D * Q)).filter fun n => u ≤ aliquotRatio ((D * Q).gcd n) ∧
      aliquotRatio ((D * Q).gcd n) ≤ v).card ≤ D * Q.totient :=
  card_gcd_aliquotRatio_mem_Icc_le hD hQ hodd hc hw

-- Rewrite rational endpoints as integer comparisons to compute complete periods in the kernel.
private theorem rational_interval {M h : ℕ} (hM : 0 < M) (hh : 0 < h) (a b : ℕ) :
    ((range M).filter (fun n => aliquotRatio (M.gcd n) ∈ Set.Icc ((a : ℝ) / h) ((b : ℝ) / h))) =
      (range M).filter (fun n =>
        a * M.gcd n ≤ s (M.gcd n) * h ∧ s (M.gcd n) * h ≤ b * M.gcd n) := by
  apply filter_congr
  intro n _
  have hg : (0 : ℝ) < M.gcd n := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left n hM)
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  simp only [Set.mem_Icc, aliquotRatio, div_le_div_iff₀ hh' hg, div_le_div_iff₀ hg hh',
    ← Nat.cast_mul, Nat.cast_le]

-- Q=D=1 includes residue zero. With Q=1 and D=4 both endpoints are attained.
example : ((range 1).filter fun n => aliquotRatio (Nat.gcd 1 n) ∈ Set.Icc 0 0) = {0} := by
  norm_num [aliquotRatio, Erdos955.s_one]

example : ((range 4).filter fun n => aliquotRatio (Nat.gcd 4 n) ∈ Set.Icc (1/2) (3/4)) =
    {0, 2} := by
  have h := rational_interval (M := 4) (h := 4) (by decide) (by decide) 2 3
  norm_num at h ⊢
  rw [h]
  decide +kernel

-- At D=1 and Q=15 equality holds in the cardinality bound for the singleton {0}.
example : ((range 15).filter fun n => aliquotRatio (Nat.gcd 15 n) ∈ Set.Icc 0 0).card = 8 := by
  have h := rational_interval (M := 15) (h := 1) (by decide) (by decide) 0 0
  norm_num at h ⊢
  rw [h]
  decide +kernel

-- D=2, Q=15. This interval has width 1/20 < 1/15. Its lower endpoint is attained.
example : ((range 30).filter fun n => aliquotRatio (Nat.gcd 30 n) ∈ Set.Icc (1/2) (11/20)) =
    {2, 4, 8, 14, 16, 22, 26, 28} := by
  have h := rational_interval (M := 30) (h := 20) (by decide) (by decide) 10 11
  norm_num at h ⊢
  rw [h]
  decide +kernel

-- At width exactly 1/Q the two endpoints for Q=3 cover all three residues, exceeding φ(3).
example : ((range 3).filter fun n => aliquotRatio (Nat.gcd 3 n) ∈ Set.Icc 0 (1/3)).card >
    Nat.totient 3 := by
  have h := rational_interval (M := 3) (h := 3) (by decide) (by decide) 0 1
  norm_num at h ⊢
  rw [h]
  decide +kernel

#print axioms ErdosSwarm.Erdos955.one_div_le_abs_sub_aliquotRatio_of_dvd
#print axioms ErdosSwarm.Erdos955.card_gcd_aliquotRatio_mem_Icc_le

end CheckAliquotRatioIntervals
