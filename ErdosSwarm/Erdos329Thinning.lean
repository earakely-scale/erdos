import ErdosSwarm.Erdos329
import FormalConjecturesForMathlib.Data.Set.CountUpTo

/-!
# Thinning a Sidon set to a prescribed upper square-root density

For a proportion `r ∈ [0, 1]`, retain the `k`th positive element precisely
when `⌊r k⌋` increases. At every cutoff the retained count is the floor of
`r` times the original count. Dividing the rounding error by `√N` makes it
tend to zero.
-/

namespace ErdosSwarm.Erdos329

open Filter
open _root_.Erdos329 (sqrtPartialDensity sidonUpperDensity)

open scoped Classical in
private theorem countUpTo_succ (A : Set ℕ) (n : ℕ) :
    A.countUpTo (n + 1) = A.countUpTo n + if n + 1 ∈ A then 1 else 0 := by
  unfold Set.countUpTo
  rw [show Set.Icc 1 (n + 1) = insert (n + 1) (Set.Icc 1 n) from
    Order.Icc_succ_right (Nat.succ_pos n)]
  split_ifs with h
  · rw [Set.inter_insert_of_mem h, Set.ncard_insert_of_notMem (by simp)
      ((Set.finite_Icc 1 n).subset Set.inter_subset_right)]
  · rw [Set.inter_insert_of_notMem h, Nat.add_zero]

private theorem exists_subset_countUpTo_floor (A : Set ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ B ⊆ A, ∀ n : ℕ, B.countUpTo n = ⌊r * (A.countUpTo n : ℝ)⌋₊ := by
  classical
  let quota (k : ℕ) := ⌊r * (k : ℝ)⌋₊
  have hstep (k : ℕ) : quota k ≤ quota (k + 1) ∧ quota (k + 1) ≤ quota k + 1 := by
    dsimp [quota]
    rw [Nat.cast_add_one, mul_add, mul_one, ← Nat.floor_add_one (mul_nonneg hr (Nat.cast_nonneg k))]
    exact ⟨Nat.floor_mono (le_add_of_nonneg_right hr), Nat.floor_mono (add_le_add le_rfl hr')⟩
  let B : Set ℕ := {n | n ∈ A ∧ quota (A.countUpTo n - 1) < quota (A.countUpTo n)}
  refine ⟨B, fun _ hn => hn.1, ?_⟩
  intro n
  change B.countUpTo n = quota (A.countUpTo n)
  induction n with
  | zero => simp [quota]
  | succ n ih =>
    rw [countUpTo_succ B, ih]
    by_cases hn : n + 1 ∈ A
    · have hcount : A.countUpTo (n + 1) = A.countUpTo n + 1 := by
        rw [countUpTo_succ, if_pos hn]
      simp only [B, Set.mem_ofPred_eq, hn, true_and, hcount, Nat.add_one_sub_one]
      obtain ⟨hlo, hhi⟩ := hstep (A.countUpTo n)
      split_ifs <;> omega
    · simp [B, hn, countUpTo_succ A n]

private theorem upperDensity_eq_mul_of_countUpTo_floor {A B : Set ℕ} (hA : IsSidon A)
    (hB : IsSidon B) {r : ℝ} (hr : 0 ≤ r)
    (hcount : ∀ n : ℕ, B.countUpTo n = ⌊r * (A.countUpTo n : ℝ)⌋₊) :
    sidonUpperDensity B = r * sidonUpperDensity A := by
  let error (n : ℕ) : ℝ := (r * (A.countUpTo n : ℝ) - (B.countUpTo n : ℝ)) / Real.sqrt n
  have herror : Tendsto error atTop (nhds 0) := by
    apply squeeze_zero (fun n => ?_) (fun n => ?_)
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ))
    · dsimp only [error]
      rw [hcount n]
      exact div_nonneg (Nat.zero_le_self_sub_floor (mul_nonneg hr (Nat.cast_nonneg _)))
        (Real.sqrt_nonneg _)
    · dsimp only [error]
      rw [hcount n]
      exact div_le_div_of_nonneg_right (Nat.self_sub_floor_lt_one _).le (Real.sqrt_nonneg _)
  have hsum : sqrtPartialDensity B + error = (fun x : ℝ => r * x) ∘ sqrtPartialDensity A := by
    funext n
    change (B.countUpTo n : ℝ) / Real.sqrt n +
      (r * (A.countUpTo n : ℝ) - (B.countUpTo n : ℝ)) / Real.sqrt n =
        r * ((A.countUpTo n : ℝ) / Real.sqrt n)
    ring
  have lower (S : Set ℕ) : atTop.IsBoundedUnder (· ≥ ·) (sqrtPartialDensity S) :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) <| Eventually.of_forall fun n =>
      div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have upper {S : Set ℕ} (hS : IsSidon S) : atTop.IsBoundedUnder (· ≤ ·) (sqrtPartialDensity S) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (sidon_density_le hS))
  have hmono : Monotone (fun x : ℝ => r * x) := fun _ _ h => mul_le_mul_of_nonneg_left h hr
  unfold sidonUpperDensity
  rw [hmono.map_limsup_of_continuousAt (sqrtPartialDensity A) (by fun_prop)
    (upper hA) (lower A).isCoboundedUnder_le, ← hsum]
  apply le_antisymm
  · simpa only [herror.liminf_eq, add_zero] using le_limsup_add (upper hB)
      (lower B).isCoboundedUnder_le herror.isBoundedUnder_le herror.isBoundedUnder_ge
  · simpa only [herror.limsup_eq, add_zero] using limsup_add_le (lower B) (upper hB)
      herror.isBoundedUnder_ge.isCoboundedUnder_le herror.isBoundedUnder_le

/-- Every density between zero and the upper square-root density of a Sidon
set is realized by a subset. -/
theorem exists_subset_sidonUpperDensity_eq {A : Set ℕ} (hA : IsSidon A) {c : ℝ}
    (hc : 0 ≤ c) (hcA : c ≤ sidonUpperDensity A) :
    ∃ B ⊆ A, sidonUpperDensity B = c := by
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨∅, Set.empty_subset _, by simp [sidonUpperDensity, sqrtPartialDensity]⟩
  have hD : 0 < sidonUpperDensity A := hc.trans_le hcA
  let r := c / sidonUpperDensity A
  have hr : 0 ≤ r := div_nonneg hc.le hD.le
  obtain ⟨B, hBA, hcount⟩ := exists_subset_countUpTo_floor A hr ((div_le_one hD).2 hcA)
  refine ⟨B, hBA, ?_⟩
  rw [upperDensity_eq_mul_of_countUpTo_floor hA (Set.IsSidon.subset hA hBA) hr hcount]
  exact div_mul_cancel₀ c hD.ne'

end ErdosSwarm.Erdos329
