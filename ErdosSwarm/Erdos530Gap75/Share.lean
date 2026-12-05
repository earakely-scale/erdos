import ErdosSwarm.Erdos530Gap75.Data

/-!
# Paired shares for the 74/75 cover in Erdős #530

In the overlap numbering, the inverse incidence exchanges `(i, j)` with
`(l - j, l - i)`. Both read the same signed displacement from the allocation table.
At full overlap the share averages the two endpoint numberings.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset
open ErdosSwarm.Erdos530Gap103 (iso isoInv)

private theorem shareNum_add_complement (P : Allocation) {l i j : ℤ}
    (hi : 0 ≤ i) (hj : j ≤ l) :
    shareNum P l i j + shareNum P l (l - j) (l - i) = 1 := by
  have hi' : l - i ≤ l := by omega
  simp only [shareNum, if_neg (not_lt.mpr hj), if_neg (not_lt.mpr hi'),
    show (l - i) - (l - j) = j - i by omega, sub_sub_cancel]
  ring

/-- In a proper overlap, the forward and inverse numberings count a node from opposite ends. -/
private theorem num_in_overlap (g : Bool × ℤ) (hproper : overlap g ≠ 512) {z : ℤ}
    (hz : z ∈ Icc (0 : ℤ) 512) (hgz : iso g z ∈ Icc (0 : ℤ) 512) :
    0 ≤ num g z ∧ num g z ≤ overlap g ∧
      num (isoInv g) (iso g z) = overlap g - num g z := by
  rcases g with ⟨b, c⟩
  cases b with
  | false =>
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · simp [iso, isoInv, overlap, num, flipped, hc, abs_of_neg hc, not_lt.mpr hc.le,
        mem_Icc] at *
      omega
    · simp [overlap] at hproper
    · simp [iso, isoInv, overlap, num, flipped, hc, abs_of_pos hc, not_lt.mpr hc.le,
        mem_Icc] at *
      omega
  | true =>
    rcases le_or_gt c 512 with hc | hc
    · simp [iso, isoInv, overlap, num, flipped, hc, not_lt.mpr hc, mem_Icc] at *
      omega
    · simp [iso, isoInv, overlap, num, flipped, hc, not_le.mpr hc, mem_Icc] at *
      omega

/-- At a repeated distance, the forward incidence and its inverse have total share one. -/
theorem share_add_share (P : Allocation) (g : Bool × ℤ) {i j : ℤ}
    (hi : i ∈ Icc (0 : ℤ) 512) (hj : j ∈ Icc (0 : ℤ) 512)
    (hgi : iso g i ∈ Icc (0 : ℤ) 512) (hgj : iso g j ∈ Icc (0 : ℤ) 512) :
    share P g i j + share P (isoInv g) (iso g j) (iso g i) = 1 := by
  have hinv : overlap (isoInv g) = overlap g := by
    rcases g with ⟨b, c⟩
    cases b <;> simp [overlap, isoInv]
  by_cases hfull : overlap g = 512
  · simp only [share, hinv, hfull, if_true]
    have hij := shareNum_add_complement P (mem_Icc.mp hi).1 (mem_Icc.mp hj).2
    have hji := shareNum_add_complement P (mem_Icc.mp hj).1 (mem_Icc.mp hi).2
    rcases g with ⟨b, c⟩
    cases b with
    | false =>
      have hc : c = 0 := by simpa [overlap] using hfull
      subst c
      simp only [iso, Bool.false_eq_true, if_false, add_zero]
      linear_combination (hij + hji) / 2
    | true =>
      have hc : c = 512 := by
        by_cases hc : c ≤ 512 <;> simp [overlap, hc] at hfull <;> omega
      subst c
      have hreflect (z : ℤ) : iso (true, 512) z = 512 - z := by simp [iso]; omega
      simp only [hreflect, sub_sub_cancel]
      linear_combination (hij + hji) / 2
  · obtain ⟨hi₀, _, hinvi⟩ := num_in_overlap g hfull hi hgi
    obtain ⟨_, hjl, hinvj⟩ := num_in_overlap g hfull hj hgj
    simp only [share, hinv, if_neg hfull, hinvi, hinvj]
    exact shareNum_add_complement P hi₀ hjl

end ErdosSwarm.Erdos530Gap75
