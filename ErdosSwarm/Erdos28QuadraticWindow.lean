import ErdosSwarm.Erdos28Four
import ErdosSwarm.Erdos28MomentComparison
import ErdosSwarm.Erdos28SidonPrefixes
import ErdosSwarm.Erdos28Windows

/-!
# An explicit finite obstruction to three ordered representations

Write `r(n)` for the number of ordered representations of `n` by a set of natural
numbers. If `r(n) ≤ 3` throughout `[H, 2L²]` and `L ≥ 4H + 100`, then at least
`L²/32` integers in `[H, L²]` have no representation. The weak Sidon bound in
`Erdos28Four` limits the number of available summands. Counting their unordered
pairs bounds how many targets they can represent.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Classical Pointwise

/-- Truncating at `L²` turns a cap through `2L²` into the tail cap required
by the weak Sidon interval estimate. -/
private theorem prefixCount_le_of_local_cap_three (A : Set ℕ) {H L : ℕ} (hL : 0 < L)
    (hcap : ∀ n ∈ Icc H (2 * L ^ 2), sumRep A n ≤ 3) :
    (prefixCount A (L ^ 2 + 1) : ℝ) ≤ L + 3 * Real.sqrt L + H + 7 := by
  let T := A ∩ Set.Iic (L ^ 2)
  have hT (n : ℕ) (hn : H ≤ n) : sumRep T n ≤ 3 := by
    by_cases htop : n ≤ 2 * L ^ 2
    · apply le_trans _ (hcap n (mem_Icc.mpr ⟨hn, htop⟩))
      rw [sumRep_def, sumRep_def]
      apply card_le_card
      intro p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1.1, hp.2.2.1⟩
    · have hmiss : n ∉ T + T := by
        rintro ⟨a, ha, b, hb, rfl⟩
        have haL : a ≤ L ^ 2 := ha.2
        have hbL : b ≤ L ^ 2 := hb.2
        exact htop (show a + b ≤ 2 * L ^ 2 by omega)
      rw [(sumRep_eq_zero_iff_not_mem_add T n).mpr hmiss]
      decide
  have h := initialSegment_le_of_sumRep_le_three hT (L ^ 2) (pow_pos hL 2)
  have hroot : ((L : ℝ) ^ 2) ^ (4⁻¹ : ℝ) = Real.sqrt L := by
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg L), Real.sqrt_eq_rpow]
    norm_num
  simpa only [T, Set.inter_assoc, Set.inter_self, prefixCount, Set.Iio_add_one_eq_Iic,
    Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg L), hroot] using h

/-- The interval contains only missing targets and sums of unordered pairs
from the prefix. -/
private theorem window_le_missing_add_pairs (A : Set ℕ) (H N : ℕ) :
    N + 1 ≤ H + ((Icc H N).filter (fun n => sumRep A n = 0)).card +
      (prefixCount A (N + 1) + 1).choose 2 := by
  have hrepr : ((Icc H N).filter fun n => ¬ sumRep A n = 0).card ≤
      prefixCount (A + A) (N + 1) := by
    rw [← Set.ncard_coe_finset, prefixCount]
    apply Set.ncard_le_ncard _ ((Set.finite_Iio _).subset Set.inter_subset_right)
    intro n hn
    obtain ⟨hn, hpos⟩ := mem_filter.mp hn
    exact ⟨by simpa only [sumRep_eq_zero_iff_not_mem_add, not_not] using hpos,
      Nat.lt_succ_of_le (mem_Icc.mp hn).2⟩
  have hpairs := hrepr.trans (prefixCount_add_self_le_choose A (N + 1))
  have hsplit := card_filter_add_card_filter_not (s := Icc H N) (fun n => sumRep A n = 0)
  rw [Nat.card_Icc] at hsplit
  omega

/-- If the ordered representation count is at most three on `[H, 2L²]`,
at least `L²/32` targets in `[H, L²]` are missing whenever `4H + 100 ≤ L`. -/
theorem sq_le_thirtytwo_mul_missing_of_cap_three (A : Set ℕ) {H L : ℕ}
    (hL : 4 * H + 100 ≤ L) (hcap : ∀ n ∈ Icc H (2 * L ^ 2), sumRep A n ≤ 3) :
    L ^ 2 ≤ 32 * ((Icc H (L ^ 2)).filter (fun n => sumRep A n = 0)).card := by
  let m := prefixCount A (L ^ 2 + 1)
  have hsize : (m : ℝ) ≤ L + 3 * Real.sqrt L + H + 7 :=
    prefixCount_le_of_local_cap_three A (by omega) hcap
  -- (√L − 12)² ≥ 0 gives 3√L ≤ L/8 + 18.
  have hm : 8 * m ≤ 11 * L := by
    have hscale : 4 * (H : ℝ) + 100 ≤ L := by exact_mod_cast hL
    have : 8 * (m : ℝ) ≤ 11 * L := by
      nlinarith only [hsize, hscale, Real.sq_sqrt (Nat.cast_nonneg L),
        sq_nonneg (Real.sqrt L - 12)]
    exact_mod_cast this
  have hpairs : 2 * (m + 1).choose 2 ≤ (m + 1) * m := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  have hcover := window_le_missing_add_pairs A H (L ^ 2)
  change L ^ 2 + 1 ≤ H + _ + (m + 1).choose 2 at hcover
  have hsquare := Nat.pow_le_pow_left hm 2
  have hlarge : 40 * L ≤ L ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right L (by omega)
  nlinarith only [hcover, hpairs, hsquare, hlarge, hm, hL]

/-- The window with cap three starting at `H` has failed by this quadratic end. -/
theorem not_feasible_three_quadratic (H : ℕ) :
    ¬ Erdos28Windows.Feasible H 3 (2 * (4 * H + 100) ^ 2) := by
  rintro ⟨S, _, hS⟩
  let L := 4 * H + 100
  have hmissing := sq_le_thirtytwo_mul_missing_of_cap_three (S : Set ℕ) (L := L)
    (H := H) le_rfl (fun n hn => (hS n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).2)
  have hempty : ((Icc H (L ^ 2)).filter fun n => sumRep (S : Set ℕ) n = 0) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    exact Nat.ne_of_gt (hS n hlo (by change n ≤ 2 * L ^ 2; omega)).1
  rw [hempty, card_empty, Nat.mul_zero] at hmissing
  exact (show 0 < L ^ 2 by dsimp [L]; positivity).not_ge hmissing

/-- The verified search returns false at the explicit cap-three end. -/
theorem search_three_quadratic (H : ℕ) :
    Erdos28Windows.search H 3 (2 * (4 * H + 100) ^ 2) = false :=
  Bool.eq_false_iff.mpr fun h => not_feasible_three_quadratic H
    ((Erdos28Windows.search_iff _ _ _).mp h)

end ErdosSwarm.Erdos28
