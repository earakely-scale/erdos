import ErdosSwarm.Erdos340Third
import ErdosSwarm.Erdos39GreedyTriples

/-!
# Counting the greedy Sidon sequence in Erdős problems 39, 340 and 156

Scanning the integers through `N` gives exactly the terms of the Formal Conjectures
sequence in `[1, N]`. The sequence is indexed from zero and starts with one.
The ordered-triple bound for the scan gives an upper bound for each term and
the asymptotic lower bound `(6 - ε) * N` for the cube of the prefix count.
-/

namespace ErdosSwarm.Erdos39

open Finset ErdosSwarm.Erdos340

private theorem scan_in_gap {k N : ℕ} (hstart : greedySidonStage (greedySidon k) = stage k)
    (hlo : greedySidon k ≤ N) (hhi : N < greedySidon (k + 1)) :
    greedySidonStage N = stage k := by
  induction N, hlo using Nat.le_induction with
  | base => exact hstart
  | succ N hlo ih =>
    have hbad : ¬ IsSidon (↑(insert (N + 1) (stage k)) : Set ℕ) := by
      simpa only [Finset.union_singleton] using not_isSidon_of_gap (Nat.lt_succ_of_le hlo) hhi
    rw [greedySidonStage, ih (by omega), if_neg hbad]

/-- At the `k`-th sequence term, the scan contains the first `k + 1` terms. -/
theorem greedySidonStage_at_term (k : ℕ) :
    greedySidonStage (greedySidon k) = stage k := by
  induction k with
  | zero => simp [greedySidon_zero', stage_zero, greedySidonStage, IsSidon]
  | succ k ih =>
    have hlt := greedySidon_lt_succ k
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : greedySidon (k + 1) ≠ 0)
    change greedySidon (k + 1) = n + 1 at hn
    have hprev : greedySidonStage n = stage k := scan_in_gap ih (by omega) (by omega)
    have hgood : IsSidon (↑(insert (greedySidon (k + 1)) (stage k)) : Set ℕ) := by
      simpa only [stage_succ, Finset.union_singleton] using
        (show IsSidon (stage (k + 1) : Set ℕ) from (greedySidon.aux (k + 1)).1.2)
    rw [hn, greedySidonStage, hprev, ← hn, if_pos hgood, stage_succ, Finset.union_singleton]

private theorem stage_eq_image_range (k : ℕ) :
    stage k = (range (k + 1)).image greedySidon := by
  induction k with
  | zero => simp [stage_zero, greedySidon_zero']
  | succ k ih =>
    rw [stage_succ, ih, Finset.union_singleton, range_add_one (n := k + 1), image_insert]

/-- The FC prefix counts precisely the sequence values in the positive closed interval. -/
theorem coe_greedySidonBelow (N : ℕ) :
    (greedySidonBelow N : Set ℕ) = Set.range greedySidon ∩ Set.Icc 1 N := by
  ext x
  change x ∈ (stage N).filter (· ≤ N) ↔ _
  rw [mem_filter, stage_eq_image_range, mem_image]
  constructor
  · rintro ⟨⟨i, _, rfl⟩, hi⟩
    have hpos := succ_le_greedySidon i
    exact ⟨⟨i, rfl⟩, by omega, hi⟩
  · rintro ⟨⟨i, rfl⟩, _, hi⟩
    have hindex := succ_le_greedySidon i
    exact ⟨⟨i, mem_range.mpr (by omega), rfl⟩, hi⟩

/-- The scan of all candidates and the FC prefix agree at every cutoff. -/
theorem greedySidonStage_eq_greedySidonBelow (N : ℕ) :
    greedySidonStage N = greedySidonBelow N := by
  have hN : N ≤ greedySidon N := (Nat.le_succ N).trans (succ_le_greedySidon N)
  rw [greedySidonStage_restrict hN, greedySidonStage_at_term]
  ext x
  change x ∈ stage N ∩ Finset.Icc 1 N ↔ x ∈ (stage N).filter (· ≤ N)
  simp only [mem_inter, mem_Icc, mem_filter]
  constructor
  · exact fun ⟨hx, _, hN⟩ => ⟨hx, hN⟩
  · rintro ⟨hx, hN⟩
    refine ⟨hx, ?_, hN⟩
    rw [stage_eq_image_range, mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have := succ_le_greedySidon i
    omega

/-- The cutoff immediately before term `k` contains exactly `k` terms. -/
theorem card_greedySidonStage_before_term (k : ℕ) :
    (greedySidonStage (greedySidon k - 1)).card = k := by
  cases k with
  | zero => simp [greedySidon_zero', greedySidonStage]
  | succ k =>
    have hlt := greedySidon_lt_succ k
    rw [scan_in_gap (greedySidonStage_at_term k) (by omega) (by omega), card_stage]

/-- The zero-indexed `k`-th term is at most `k + 1 + (k + 1).choose 3`. -/
theorem greedySidon_le_add_choose (k : ℕ) :
    greedySidon k ≤ k + 1 + (k + 1).choose 3 := by
  have h := greedySidonStage_card_choose_bound (greedySidon k - 1)
  rw [card_greedySidonStage_before_term] at h
  omega

open Filter

/-- Eventually the cube of the FC prefix count is at least `(6 - ε) * N`. -/
theorem eventually_mul_le_cube_card_greedySidonBelow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (6 - ε) * (N : ℝ) ≤ ((greedySidonBelow N).card : ℝ) ^ 3 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (30 / ε)
  filter_upwards [eventually_ge_atTop (greedySidon K)] with N hN
  rw [← greedySidonStage_eq_greedySidonBelow]
  let c := (greedySidonStage N).card
  change (6 - ε) * (N : ℝ) ≤ (c : ℝ) ^ 3
  have hcount : K + 1 ≤ c := by
    simpa only [greedySidonStage_at_term, card_stage] using
      card_le_card (greedySidonStage_mono hN)
  have hKc : (K : ℝ) ≤ c := by exact_mod_cast (Nat.le_succ K).trans hcount
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hlarge : (30 : ℝ) ≤ ε * c := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hK.le.trans hKc)
  -- When c³ ≤ 6N, this estimate absorbs the linear error 5c into εN.
  have hsmall : 30 * (c : ℝ) ≤ ε * (c : ℝ) ^ 3 := calc
    30 * (c : ℝ) ≤ ε * c * c := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg _)
    _ ≤ ε * c * c * c := le_mul_of_one_le_right (by positivity) hc1
    _ = _ := by ring
  have hfinite : 6 * (N : ℝ) ≤ (c : ℝ) ^ 3 + 5 * c := by
    exact_mod_cast six_mul_le_greedySidonStage_cube_add N
  by_cases h : (c : ℝ) ^ 3 ≤ 6 * N
  · nlinarith only [hfinite, hsmall, mul_le_mul_of_nonneg_left h hε.le]
  · nlinarith only [lt_of_not_ge h, mul_nonneg hε.le (Nat.cast_nonneg N)]

end ErdosSwarm.Erdos39
