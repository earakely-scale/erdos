import ErdosSwarm.Erdos28Integers
import ErdosSwarm.Erdos39FamilyPrefixes

/-!
# Sparse two-sided windows of an integer Sidon set

`Erdos28Integers.lean` builds a Sidon set `A ⊆ ℤ` with `A + A = ℤ`. Here every Sidon set of integers is
shown to be sparse in some window that is symmetric up to one endpoint: for each `m` there is a `j ≤ m`
such that `A` has at most `8 · 2 ^ (m + j) / √(m + 1)` elements in `[-4 ^ (m + j), 4 ^ (m + j))`.

The nonnegative elements `x` are moved to `x + 1` and the negative elements `x` to `-x`, so each half
becomes a set of positive integers in which every positive difference occurs at most once, and `0` is
counted only in the first half. The common four-adic cutoff of `Erdos39FamilyPrefixes.lean` for these
two sets gives one window for both halves.

This is a statement about sets of integers. It gives no new bound for Problem 28, which is about sets of
natural numbers and stays open.
-/

namespace ErdosSwarm.Erdos28

open Finset
open Erdos530Gap (differenceStarts)

/-- For every `m`, a Sidon set of integers is sparse in the window `[-4 ^ (m + j), 4 ^ (m + j))` for some
`j ≤ m`. The same `j` serves the negative and the nonnegative half. -/
theorem exists_sparse_int_prefix (A : Set ℤ) (hA : IsSidon A) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (A ∩ Set.Ico (-(4 ^ (m + j) : ℤ)) (4 ^ (m + j))).ncard ^ 2 ≤
      64 * 4 ^ (m + j) := by
  classical
  -- the nonnegative half, moved by one, and the reflected negative half
  let P : Finset ℕ := (Icc 1 (4 ^ (m + m))).filter fun k => (k : ℤ) - 1 ∈ A
  let N : Finset ℕ := (Icc 1 (4 ^ (m + m))).filter fun k => -(k : ℤ) ∈ A
  have hP (d : ℕ) (hd : 1 ≤ d) : (differenceStarts P d).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [differenceStarts, P, mem_filter] at ha hb
    rcases hA _ ha.2.2 _ hb.2.2 _ hb.1.2 _ ha.1.2 (by push_cast; ring) with h | h <;> omega
  have hN (d : ℕ) (hd : 1 ≤ d) : (differenceStarts N d).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [differenceStarts, N, mem_filter] at ha hb
    rcases hA _ ha.2.2 _ hb.2.2 _ hb.1.2 _ ha.1.2 (by push_cast; ring) with h | h <;> omega
  obtain ⟨j, hj, h⟩ := Erdos39.exists_sparse_pow_four_family_prefix_of_bounded_differences
    ![P, N] 1 m (Fin.forall_fin_two.2 ⟨fun d hd _ => hP d hd, fun d hd _ => hN d hd⟩)
  refine ⟨j, hj, le_trans ?_ (h.trans_eq (by norm_num))⟩
  rw [Fin.sum_univ_two]
  change _ ≤ (m + 1) * ((P ∩ Icc 1 (4 ^ (m + j))).card + (N ∩ Icc 1 (4 ^ (m + j))).card) ^ 2
  have hle : 4 ^ (m + j) ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : ((4 ^ (m + j) : ℕ) : ℤ) = 4 ^ (m + j) := by push_cast; rfl
  have hsub : A ∩ Set.Ico (-(4 ^ (m + j) : ℤ)) (4 ^ (m + j)) ⊆
      ((P ∩ Icc 1 (4 ^ (m + j))).image (fun k : ℕ => (k : ℤ) - 1) ∪
        (N ∩ Icc 1 (4 ^ (m + j))).image (fun k : ℕ => -(k : ℤ)) : Finset ℤ) := by
    rintro x ⟨hx, hl, hu⟩
    rw [← hcast] at hl hu
    simp only [P, N, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe, mem_inter,
      mem_filter, mem_Icc]
    rcases le_or_gt 0 x with h0 | h0
    · have hk : ((x + 1).toNat : ℤ) - 1 = x := by omega
      exact .inl ⟨(x + 1).toNat, ⟨⟨by omega, by rwa [hk]⟩, by omega⟩, hk⟩
    · have hk : -((-x).toNat : ℤ) = x := by omega
      exact .inr ⟨(-x).toNat, ⟨⟨by omega, by rwa [hk]⟩, by omega⟩, hk⟩
  gcongr
  calc _ ≤ _ := Set.ncard_le_ncard hsub (finite_toSet _)
    _ ≤ _ := by
      rw [Set.ncard_coe_finset]
      exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

end ErdosSwarm.Erdos28
