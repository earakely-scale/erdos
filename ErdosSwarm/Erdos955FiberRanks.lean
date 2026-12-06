import ErdosSwarm.Erdos955FiniteTargets

/-!
# The first inputs in each aliquot fibre

Number the positive inputs with a given aliquot sum in increasing order. Keeping
the first `K` in each fibre gives one subset of the natural numbers for all input
cutoffs. The Erdős–Granville–Pomerance–Spiro conjecture is equivalent to being
able to make the omitted proportion arbitrarily small by choosing `K`.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)

/-- The position of a positive input in the increasing sequence of inputs with
the same aliquot sum. The first position is one, and the rank of zero is zero. -/
def aliquotFiberRank (n : ℕ) : ℕ := aliquotFiberCard n (s n)

/-- Positive inputs omitted on keeping the first `K` in every aliquot fibre.
This set is defined independently of the cutoff. -/
def aliquotRankExceptions (K : ℕ) : Set ℕ := {n | 0 < n ∧ K < aliquotFiberRank n}

instance (K n : ℕ) : Decidable (n ∈ aliquotRankExceptions K) :=
  inferInstanceAs (Decidable (0 < n ∧ K < aliquotFiberRank n))

private theorem card_filter_Ioc_succ (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    ((Ioc 0 (X + 1)).filter P).card =
      ((Ioc 0 X).filter P).card + (if P (X + 1) then 1 else 0) := by
  have h : insert (X + 1) (Ioc 0 X) = Ioc 0 (X + 1) :=
    insert_Ioc_right_eq_Ioc_succ (Nat.zero_le X)
  rw [← h, filter_insert]
  split <;> simp_all

private theorem aliquotFiberCard_succ (X a : ℕ) :
    aliquotFiberCard (X + 1) a =
      aliquotFiberCard X a + (if s (X + 1) = a then 1 else 0) :=
  card_filter_Ioc_succ (fun n => s n = a) X

private theorem aliquotFiberCard_mono (a : ℕ) : Monotone (fun X => aliquotFiberCard X a) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right h))

/-- Each fibre loses precisely its excess above `K` when keeping the first
`K` inputs in the fibre. The cutoff `X` is inclusive. -/
theorem card_aliquotFiberRank_gt_in_fiber (X a K : ℕ) :
    ((Ioc 0 X).filter fun n => n ∈ aliquotRankExceptions K ∧ s n = a).card =
      aliquotFiberCard X a - K := by
  induction X with
  | zero => simp [aliquotFiberCard]
  | succ X ih =>
    rw [card_filter_Ioc_succ, ih, aliquotFiberCard_succ]
    by_cases h : s (X + 1) = a
    · have hr : aliquotFiberRank (X + 1) = aliquotFiberCard X a + 1 := by
        simp [aliquotFiberRank, h, aliquotFiberCard_succ]
      have hmem : X + 1 ∈ aliquotRankExceptions K ↔ K < aliquotFiberCard X a + 1 := by
        simp [aliquotRankExceptions, hr]
      simp only [hmem, h, and_true, if_true]
      split <;> omega
    · simp [h]

/-- The number omitted through `X` is the sum of the excess sizes of its
fibres, over every output attained on the positive inputs through `X`. -/
theorem card_aliquotFiberRank_gt (X K : ℕ) :
    ((Ioc 0 X).filter (· ∈ aliquotRankExceptions K)).card =
      ∑ a ∈ (Ioc 0 X).image s, (aliquotFiberCard X a - K) := by
  let D := (Ioc 0 X).filter (· ∈ aliquotRankExceptions K)
  calc
    _ = ∑ a ∈ (Ioc 0 X).image s, (D.filter fun n => s n = a).card :=
      card_eq_sum_card_fiberwise fun n hn => mem_image_of_mem s (mem_filter.mp hn).1
    _ = _ := by
      apply sum_congr rfl
      intro a _
      simpa only [D, filter_filter] using card_aliquotFiberRank_gt_in_fiber X a K

private theorem aliquotFiberRank_lt {m n : ℕ} (hmn : m < n) (hs : s m = s n) :
    aliquotFiberRank m < aliquotFiberRank n := by
  cases n with
  | zero => omega
  | succ n =>
    have hle := aliquotFiberCard_mono (s (n + 1)) (Nat.le_of_lt_succ hmn)
    simpa [aliquotFiberRank, hs, aliquotFiberCard_succ] using Nat.lt_succ_of_le hle

/-- A fixed rank selects at most one positive input for each aliquot sum. -/
theorem injOn_s_aliquotFiberRank (r : ℕ) :
    Set.InjOn s {n | 0 < n ∧ aliquotFiberRank n = r} := by
  intro m hm n hn hs
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim ((aliquotFiberRank_lt h hs).ne (hm.2.trans hn.2.symm))
  · exact h
  · exact False.elim ((aliquotFiberRank_lt h hs.symm).ne (hn.2.trans hm.2.symm))

/-- In each fibre of size greater than `2 * K`, at least half of the inputs
have rank greater than `K`. -/
theorem card_heavy_aliquot_inputs_le_twice_card_rank_gt (X K : ℕ) :
    ((Ioc 0 X).filter fun n => 2 * K < aliquotFiberCard X (s n)).card ≤
      2 * ((Ioc 0 X).filter (· ∈ aliquotRankExceptions K)).card := by
  let B := ((Ioc 0 X).image s).filter fun a => 2 * K < aliquotFiberCard X a
  have heq : (Ioc 0 X).filter (fun n => 2 * K < aliquotFiberCard X (s n)) =
      (Ioc 0 X).filter fun n => s n ∈ B :=
    filter_congr fun n hn => by simp [B, mem_image_of_mem s hn]
  calc
    _ = ∑ a ∈ B, aliquotFiberCard X a := by
      rw [heq, ← sum_card_fiberwise_eq_card_filter]
      rfl
    _ ≤ ∑ a ∈ B, 2 * (aliquotFiberCard X a - K) := by
      apply sum_le_sum
      intro a ha
      have : 2 * K < aliquotFiberCard X a := (mem_filter.mp ha).2
      omega
    _ = 2 * ∑ a ∈ B, (aliquotFiberCard X a - K) := (mul_sum ..).symm
    _ ≤ _ := by
      rw [card_aliquotFiberRank_gt]
      exact Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (filter_subset ..))

/-- The pinned conjecture is equivalent to omitting arbitrarily few inputs
when retaining the first `K` in each fibre. Each choice of `K` gives the same
exceptional set at every cutoff. -/
theorem erdos_955_iff_aliquotFiberRank :
    (type_of% @_root_.Erdos955.erdos_955) ↔
      ∀ η > (0 : ℝ), ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
        (((Ioc 0 X).filter (· ∈ aliquotRankExceptions K)).card : ℝ) ≤ η * X := by
  rw [erdos_955_iff_heavyFiberBound]
  constructor
  · intro h η hη
    obtain ⟨K, hK⟩ := h η hη
    refine ⟨K, hK.mono fun X hX => ?_⟩
    apply le_trans _ hX
    apply Nat.cast_le.mpr
    apply card_le_card
    exact monotone_filter_right _ fun n hn h =>
      h.2.trans_le (aliquotFiberCard_mono (s n) (mem_Ioc.mp hn).2)
  · intro h η hη
    obtain ⟨K, hK⟩ := h (η / 2) (half_pos hη)
    refine ⟨2 * K, hK.mono fun X hX => ?_⟩
    calc
      _ ≤ 2 * (((Ioc 0 X).filter (· ∈ aliquotRankExceptions K)).card : ℝ) := by
        exact_mod_cast card_heavy_aliquot_inputs_le_twice_card_rank_gt X K
      _ ≤ 2 * (η / 2 * X) := mul_le_mul_of_nonneg_left hX zero_le_two
      _ = η * X := by ring

end ErdosSwarm.Erdos955
