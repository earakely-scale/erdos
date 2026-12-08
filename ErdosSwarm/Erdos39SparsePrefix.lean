import ErdosSwarm.Erdos329
import ErdosSwarm.Erdos39BoundedDifferences

/-!
# Sparse prefixes of Sidon sets

A positive difference in a Sidon set has at most one starting point. The finite
four-adic bound with multiplicity one gives a sparse prefix among the powers of
four from 4^m to 4^(2m). This is a finite form of the logarithmic liminf bound
attributed to Erdős in Formal Conjectures #1191, which cites Halberstam and Roth,
*Sequences*, vol. I (1966).
-/

namespace ErdosSwarm.Erdos39

open Finset
open Erdos530Gap (differenceStarts)
open scoped Classical

private noncomputable def prefixPoints (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (· ∈ A)

private lemma prefix_inter_card (A : Set ℕ) {n : ℕ} (T : Finset ℕ) (hT : T ⊆ Icc 1 n) :
    (prefixPoints A n ∩ T).card = (A ∩ (T : Set ℕ)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [prefixPoints, mem_coe, mem_inter, mem_filter, Set.mem_inter_iff]
  exact ⟨fun ⟨⟨_, ha⟩, ht⟩ => ⟨ha, ht⟩, fun ⟨ha, ht⟩ => ⟨⟨hT ht, ha⟩, ht⟩⟩

private lemma card_differenceStarts_prefix_le_one {A : Set ℕ} (hA : IsSidon A) (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) : (differenceStarts (prefixPoints A n) d).card ≤ 1 := by
  have hS : IsSidon (prefixPoints A n : Set ℕ) :=
    Set.IsSidon.subset hA fun _ hx => (mem_filter.mp hx).2
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx, hxd⟩ := mem_filter.mp hx
  obtain ⟨hy, hyd⟩ := mem_filter.mp hy
  exact (Finset.IsSidon.eq_of_tsub hS hxd hx hyd hy (by omega) (by omega) (by simp)).2

/-- The sum of the squared block counts is at most the total number of points
plus twice the number of possible positive differences within a block. -/
theorem sum_sq_block_counts_le (A : Set ℕ) (hA : IsSidon A) (L q : ℕ) :
    ∑ i ∈ range q, (A ∩ Set.Ioc (i * L) ((i + 1) * L)).ncard ^ 2 ≤
      2 * (L - 1) + (A ∩ Set.Icc 1 (q * L)).ncard := by
  let S := prefixPoints A (q * L)
  have htotal : ∑ d ∈ Ico 1 L, (differenceStarts S d).card ≤ L - 1 := calc
    _ ≤ ∑ _d ∈ Ico 1 L, 1 := sum_le_sum fun _ hd =>
      card_differenceStarts_prefix_le_one hA _ (mem_Ico.mp hd).1
    _ = _ := by simp
  have hblock (i : ℕ) (hi : i ∈ range q) :
      (S ∩ Ioc (i * L) ((i + 1) * L)).card = (A ∩ Set.Ioc (i * L) ((i + 1) * L)).ncard := by
    rw [prefix_inter_card]
    · simp
    · intro x hx
      obtain ⟨h₀, h₁⟩ := mem_Ioc.mp hx
      exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt h₀, h₁.trans (Nat.mul_le_mul_right L (mem_range.mp hi))⟩
  have h := sum_sq_block_counts_le_differenceStarts S L q
  rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (hblock i hi)),
    prefix_inter_card _ _ Subset.rfl, coe_Icc] at h
  omega

/-- Between the powers 4^m and 4^(2m), every Sidon set has a prefix whose
squared count divided by its length is at most 16/(m+1). -/
theorem exists_sparse_pow_four_prefix (A : Set ℕ) (hA : IsSidon A) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (A ∩ Set.Icc 1 (4 ^ (m + j))).ncard ^ 2 ≤ 16 * 4 ^ (m + j) := by
  let S := prefixPoints A (4 ^ (m + m))
  obtain ⟨j, hj, h⟩ := exists_sparse_pow_four_prefix_of_bounded_differences S 1 m
    (fun _ hd _ => card_differenceStarts_prefix_le_one hA _ hd)
  have hle : 4 ^ (m + j) ≤ (4 : ℕ) ^ (m + m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [prefix_inter_card _ _ (Icc_subset_Icc_right hle), coe_Icc] at h
  exact ⟨j, hj, h⟩

end ErdosSwarm.Erdos39
