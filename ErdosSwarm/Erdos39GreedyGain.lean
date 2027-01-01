import ErdosSwarm.Erdos39GreedySequence
import ErdosSwarm.Erdos39TripleDiscrepancy

/-!
# A strict constant gain for the greedy Sidon sequence

For the first 10000m targets the comparison of greedy coverage with a
deficient window saves one part in ten billion in the leading cubic term.
We keep the full prefix through N, rounding down only the target interval.
The saving eventually absorbs the quadratic error. The exponent is still 1/3.
-/

namespace ErdosSwarm.Erdos39

open Finset Filter

private theorem compare_windows {m w k t : ℕ} (hm : 0 < m) (hw : w ≤ 10000 * m)
    (hk : 36 * 10 ^ 10 * (k ^ 2 + k + 10000) ≤ k ^ 3)
    (low : 6 * w ≤ t + 6 * (k ^ 2 + k))
    (high : m * (10 ^ 10 * t + k ^ 3) < 10 ^ 6 * w * k ^ 3) :
    6 * 10 ^ 10 * (10000 * m) + k ^ 3 ≤ 10 ^ 10 * k ^ 3 + 6 * 10 ^ 10 * (k ^ 2 + k) := by
  have pos : 6 * 10 ^ 10 * m ≤ 10 ^ 6 * k ^ 3 := by
    by_contra! hn
    linarith only [Nat.mul_le_mul_left (10 ^ 10 * m) low, high,
      Nat.mul_le_mul_left w hn.le, Nat.mul_le_mul_left m hk, Nat.zero_le (m * k ^ 2),
      Nat.zero_le (m * k), hm]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hw
  apply Nat.le_of_mul_le_mul_left _ hm
  linarith only [Nat.mul_le_mul_left (10 ^ 10 * m) low, high, Nat.mul_le_mul_left d pos,
    congrArg (fun x => x * (10 ^ 6 * k ^ 3)) hd, congrArg (fun x => x * (6 * 10 ^ 10 * m)) hd]

/-- An explicit cutoff for the gain, in terms of the number of chosen points.
The extra unit on the left lets us apply this just before a new term. -/
theorem greedy_cube_gain (N : ℕ) (hk : 10 ^ 12 ≤ (greedySidonStage N).card) :
    (6 * 10 ^ 10 + 5) * (N + 1) ≤ 10 ^ 10 * (greedySidonStage N).card ^ 3 := by
  let S := greedySidonStage N
  let k := S.card
  change 10 ^ 12 ≤ k at hk
  have hkN : k ≤ N := (card_le_card (greedySidonStage_subset_Icc N)).trans_eq (by simp)
  have err : 36 * 10 ^ 10 * (k ^ 2 + k + 10000) ≤ k ^ 3 := by
    linarith only [Nat.mul_le_mul_right (k ^ 2) hk, Nat.mul_le_mul_right k hk, hk]
  let m := N / 10000
  have hm : 0 < m := by unfold m; omega
  obtain ⟨W, hw, high⟩ := exists_deficient_window S (by change 0 < k; omega) m hm
  have sub : W ⊆ Icc 1 N := hw.trans (Icc_subset_Icc le_rfl (Nat.mul_div_le N 10000))
  have size : W.card ≤ 10000 * m := (card_le_card hw).trans_eq (by simp)
  have gain := compare_windows hm size err (greedy_window_bound sub) high
  have hn : N + 1 ≤ 10000 * m + 10000 := by unfold m; omega
  change (6 * 10 ^ 10 + 5) * (N + 1) ≤ 10 ^ 10 * k ^ 3
  omega

/-- The cube of the Formal Conjectures prefix count eventually exceeds
`(6 + 5 · 10⁻¹⁰) N`. -/
theorem eventually_greedy_cube_gain :
    ∀ᶠ N : ℕ in atTop, (6 + 5 / 10 ^ 10 : ℝ) * N < ((greedySidonBelow N).card : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop (greedySidon (10 ^ 12))] with N hn
  rw [← greedySidonStage_eq_greedySidonBelow]
  have hk : 10 ^ 12 ≤ (greedySidonStage N).card := by
    have h := card_le_card (greedySidonStage_mono hn)
    rw [greedySidonStage_at_term, ErdosSwarm.Erdos340.card_stage] at h
    omega
  have h : (6 * 10 ^ 10 + 5 : ℝ) * (N + 1) ≤ 10 ^ 10 * ((greedySidonStage N).card : ℝ) ^ 3 := by
    exact_mod_cast greedy_cube_gain N hk
  linarith only [h, Nat.cast_nonneg (α := ℝ) N]

/-- A leading constant strictly less than 1/6 for the zero-indexed term. -/
theorem greedy_term_gain (k : ℕ) (hk : 10 ^ 12 ≤ k) :
    (6 * 10 ^ 10 + 5) * greedySidon k ≤ 10 ^ 10 * k ^ 3 := by
  have size := card_greedySidonStage_before_term k
  have h := greedy_cube_gain (greedySidon k - 1) (hk.trans_eq size.symm)
  rw [size, Nat.sub_add_cancel ((Nat.le_add_left 1 k).trans
    (ErdosSwarm.Erdos340.succ_le_greedySidon k))] at h
  exact h

end ErdosSwarm.Erdos39
