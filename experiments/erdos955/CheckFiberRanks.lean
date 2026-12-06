import ErdosSwarm

/-! Root-import checks for the ranks of positive inputs within their aliquot fibres. -/

namespace CheckFiberRanks

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private abbrev RankBound : Prop :=
  ∀ η > (0 : ℝ), ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
    (((Ioc 0 X).filter fun n => 0 < n ∧
      K < ((Ioc 0 n).filter fun m => s m = s n).card).card : ℝ) ≤ η * X

example (h : type_of% @_root_.Erdos955.erdos_955) : RankBound :=
  erdos_955_iff_aliquotFiberRank.mp h

example (h : RankBound) : type_of% @_root_.Erdos955.erdos_955 :=
  erdos_955_iff_aliquotFiberRank.mpr h

example (X a K : ℕ) :
    ((Ioc 0 X).filter fun n => n ∈ aliquotRankExceptions K ∧ s n = a).card =
      ((Ioc 0 X).filter fun n => s n = a).card - K :=
  card_aliquotFiberRank_gt_in_fiber X a K

example (X K : ℕ) :
    ((Ioc 0 X).filter (· ∈ aliquotRankExceptions K)).card =
      ∑ a ∈ (Ioc 0 X).image s, (((Ioc 0 X).filter fun n => s n = a).card - K) :=
  card_aliquotFiberRank_gt X K

example (r : ℕ) : Set.InjOn s {n | 0 < n ∧ aliquotFiberRank n = r} :=
  injOn_s_aliquotFiberRank r

example (X K : ℕ) :
    ((Ioc 0 X).filter fun n => 2 * K < ((Ioc 0 X).filter fun m => s m = s n).card).card ≤
      2 * ((Ioc 0 X).filter (· ∈ aliquotRankExceptions K)).card :=
  card_heavy_aliquot_inputs_le_twice_card_rank_gt X K

example (K : ℕ) : ((Ioc 0 0).filter (· ∈ aliquotRankExceptions K)).card = 0 := by simp

example (K : ℕ) : 0 ∉ aliquotRankExceptions K := by
  simp [aliquotRankExceptions, aliquotFiberRank, aliquotFiberCard]

example (X : ℕ) : (Ioc 0 X).filter (· ∈ aliquotRankExceptions 0) = Ioc 0 X := by
  apply filter_true_of_mem
  intro n hn
  refine ⟨(mem_Ioc.mp hn).1, ?_⟩
  change 0 < ((Ioc 0 n).filter fun m => s m = s n).card
  exact card_pos.mpr ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, le_rfl⟩, rfl⟩⟩

example (X a K : ℕ) (ha : aliquotFiberCard X a = 0) :
    ((Ioc 0 X).filter fun n => n ∈ aliquotRankExceptions K ∧ s n = a).card = 0 := by
  rw [card_aliquotFiberRank_gt_in_fiber, ha, Nat.zero_sub]

-- Only the positive input 1 has output zero through 25. Each new prime adds
-- one to the rank in the fibre over 1.
example : aliquotFiberRank 0 = 0 ∧ aliquotFiberRank 1 = 1 ∧
    aliquotFiberRank 2 = 1 ∧ aliquotFiberRank 3 = 2 ∧ aliquotFiberRank 23 = 9 ∧
    aliquotFiberCard 25 0 = 1 ∧ aliquotFiberCard 25 2 = 0 := by decide +kernel

-- At X = 10 the fibre has size exactly 2K, and at X = 12 it exceeds 2K.
private def omittedInFibre (X a K : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => n ∈ aliquotRankExceptions K ∧ s n = a

example : aliquotFiberCard 10 1 = 4 ∧ omittedInFibre 10 1 2 = {5, 7} ∧
    aliquotFiberCard 12 1 = 5 ∧ omittedInFibre 12 1 2 = {5, 7, 11} ∧
    omittedInFibre 12 1 5 = ∅ := by decide +kernel

-- The second input with output 6 is exactly the inclusive endpoint 25.
-- The ninth prime also stays in its fibre at threshold nine.
example : aliquotFiberRank 6 = 1 ∧ aliquotFiberRank 25 = 2 ∧
    25 ∈ aliquotRankExceptions 1 ∧ 25 ∉ aliquotRankExceptions 2 ∧
    23 ∈ aliquotRankExceptions 8 ∧ 23 ∉ aliquotRankExceptions 9 := by decide +kernel

example : ((Ioc 0 24).filter (· ∈ aliquotRankExceptions 1)).card = 8 ∧
    ((Ioc 0 25).filter (· ∈ aliquotRankExceptions 1)).card = 9 ∧
    (Ioc 0 25).filter (· ∈ aliquotRankExceptions 2) = {5, 7, 11, 13, 17, 19, 23} := by
  decide +kernel

#print axioms card_aliquotFiberRank_gt_in_fiber
#print axioms card_aliquotFiberRank_gt
#print axioms injOn_s_aliquotFiberRank
#print axioms card_heavy_aliquot_inputs_le_twice_card_rank_gt
#print axioms erdos_955_iff_aliquotFiberRank

end CheckFiberRanks
