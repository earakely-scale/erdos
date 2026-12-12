import ErdosSwarm.Erdos28BaseFiveSeries
import Mathlib.Combinatorics.Additive.Energy

/-!
# Additive energy of the base-five digit blocks for Erdős #28

For the digits `{0, 1, 3}`, the ordered representations of each residue below
`5^k` split into an ordinary count `a` and an overflow count `b`. Summing
`a² + b²` gives the additive energy of the finite digit block. The five
possible next digits act on this sum and the overlap sum of `a * b` by the
matrix with rows `(15, 20)` and `(2, 4)`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset
open scoped Pointwise

/-- The additive energy of the base-five block of width `k` with digits `{0, 1, 3}`. -/
def baseFiveEnergy (k : ℕ) : ℕ :=
  (digitBlock 5 {0, 1, 3} k).addEnergy (digitBlock 5 {0, 1, 3} k)

/-- Sum of the products of the ordinary and overflow counts at each residue. -/
noncomputable def baseFiveOverlap (k : ℕ) : ℕ :=
  ∑ n ∈ range (5 ^ k), (baseFivePair k n).1 * (baseFivePair k n).2

/-- Second moment of the infinite digit family's representation count below `5^k`. -/
noncomputable def baseFivePrefixSq (k : ℕ) : ℕ :=
  ∑ n ∈ range (5 ^ k), sumRep (digitFamily 5 {0, 1, 3}) n ^ 2

/-- Ordered sums of a set in `[0,q)` lie in `[0,2q)`. Their squared
multiplicities count all additive quadruples. -/
theorem addEnergy_self_eq_sum_range_sumRep_sq {S : Finset ℕ} {q : ℕ} (hS : S ⊆ range q) :
    S.addEnergy S = ∑ n ∈ range (q + q), sumRep (S : Set ℕ) n ^ 2 := by
  classical
  have fiber (n : ℕ) :
      ((S ×ˢ S).filter fun p => p.1 + p.2 = n).card = sumRep (S : Set ℕ) n := by
    rw [sumRep_def]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal, mem_coe]
    exact and_comm
  rw [addEnergy_eq_sum_sq']
  simp_rw [fiber]
  apply sum_subset
  · intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hn
    exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (hS ha)) (mem_range.mp (hS hb)))
  · intro n _ hn
    have hz := (Erdos28.sumRep_eq_zero_iff_not_mem_add (S : Set ℕ) n).2 (by rwa [← coe_add])
    simp only [hz, zero_pow (by decide : 2 ≠ 0)]

/-- Each ordered pair contributes to either the ordinary or the overflow count. -/
theorem baseFiveEnergy_eq_sum_pair (k : ℕ) :
    baseFiveEnergy k = ∑ n ∈ range (5 ^ k),
      ((baseFivePair k n).1 ^ 2 + (baseFivePair k n).2 ^ 2) := by
  rw [baseFiveEnergy, addEnergy_self_eq_sum_range_sumRep_sq
    (digitBlock_subset_range (by decide : ({0, 1, 3} : Finset ℕ) ⊆ range 5) k),
    sum_range_add, sum_add_distrib]
  rfl

/-- The empty block has a single additive quadruple. -/
theorem baseFiveEnergy_zero : baseFiveEnergy 0 = 1 := by
  simp [baseFiveEnergy_eq_sum_pair, baseFivePair_zero]

/-- The empty block has no overflow. -/
theorem baseFiveOverlap_zero : baseFiveOverlap 0 = 0 := by
  simp [baseFiveOverlap, baseFivePair_zero]

private theorem energy_step (p : ℕ × ℕ) :
    (∑ r ∈ range 5, ((baseFiveStep r p).1 ^ 2 + (baseFiveStep r p).2 ^ 2)) =
      15 * (p.1 ^ 2 + p.2 ^ 2) + 20 * (p.1 * p.2) := by
  simp only [sum_range_succ, sum_range_zero, baseFiveStep]
  ring

private theorem overlap_step (p : ℕ × ℕ) :
    (∑ r ∈ range 5, (baseFiveStep r p).1 * (baseFiveStep r p).2) =
      2 * (p.1 ^ 2 + p.2 ^ 2) + 4 * (p.1 * p.2) := by
  simp only [sum_range_succ, sum_range_zero, baseFiveStep]
  ring

/-- Adding one high digit gives the first row of the energy recurrence. -/
theorem baseFiveEnergy_succ (k : ℕ) :
    baseFiveEnergy (k + 1) = 15 * baseFiveEnergy k + 20 * baseFiveOverlap k := by
  rw [baseFiveEnergy_eq_sum_pair, sum_baseFivePair_succ (fun p => p.1 ^ 2 + p.2 ^ 2)]
  simp_rw [energy_step]
  simp only [sum_add_distrib, ← mul_sum, baseFiveEnergy_eq_sum_pair, baseFiveOverlap]

/-- Adding one high digit gives the second row of the energy recurrence. -/
theorem baseFiveOverlap_succ (k : ℕ) :
    baseFiveOverlap (k + 1) = 2 * baseFiveEnergy k + 4 * baseFiveOverlap k := by
  rw [baseFiveOverlap, sum_baseFivePair_succ (fun p => p.1 * p.2)]
  simp only [overlap_step, sum_add_distrib, ← mul_sum, baseFiveEnergy_eq_sum_pair, baseFiveOverlap]

/-- Eliminating the overlap gives a second-order recurrence with trace 19 and determinant 20. -/
theorem baseFiveEnergy_recurrence (k : ℕ) :
    baseFiveEnergy (k + 2) + 20 * baseFiveEnergy k = 19 * baseFiveEnergy (k + 1) := by
  rw [baseFiveEnergy_succ (k + 1), baseFiveEnergy_succ k, baseFiveOverlap_succ k]
  ring

/-- At width `k` the prefix includes all ordinary counts. At width `k+1`
it includes every possible sum of two width-`k` words. -/
theorem baseFivePrefixSq_energy_bounds (k : ℕ) :
    baseFivePrefixSq k ≤ baseFiveEnergy k ∧ baseFiveEnergy k ≤ baseFivePrefixSq (k + 1) := by
  let B := digitBlock 5 {0, 1, 3} k
  have hs : B ⊆ range (5 ^ k) :=
    digitBlock_subset_range (by decide : ({0, 1, 3} : Finset ℕ) ⊆ range 5) k
  have hB : (B : Set ℕ) ⊆ digitFamily 5 {0, 1, 3} :=
    Set.subset_iUnion (fun j => (digitBlock 5 {0, 1, 3} j : Set ℕ)) k
  have hE : baseFiveEnergy k = ∑ n ∈ range (5 ^ k + 5 ^ k), sumRep (B : Set ℕ) n ^ 2 :=
    addEnergy_self_eq_sum_range_sumRep_sq hs
  rw [hE]
  constructor
  · calc
      baseFivePrefixSq k = ∑ n ∈ range (5 ^ k), sumRep (B : Set ℕ) n ^ 2 := by
        exact sum_congr rfl fun n hn => congrArg (· ^ 2)
          (sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) (mem_range.mp hn))
      _ ≤ _ := sum_le_sum_of_subset (range_mono (Nat.le_add_right _ _))
  · calc
      _ ≤ ∑ n ∈ range (5 ^ k + 5 ^ k), sumRep (digitFamily 5 {0, 1, 3}) n ^ 2 :=
        sum_le_sum fun n _ => Nat.pow_le_pow_left (sumRep_mono_set hB n) 2
      _ ≤ baseFivePrefixSq (k + 1) := by
        apply sum_le_sum_of_subset
        apply range_mono
        rw [pow_succ]
        omega

end ErdosSwarm.Erdos28Windows
