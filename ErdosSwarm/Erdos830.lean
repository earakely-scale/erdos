import FormalConjectures.ErdosProblems.«830»
import ErdosSwarm.Erdos955CycleMinima

/-!
# The number of amicable pairs is sublinear

An amicable pair is determined by its smaller member, which returns to itself
after two applications of the aliquot sum. The density-zero theorem for
bounded-period returns therefore gives Erdős's `A(x) = o(x)` from *On amicable
numbers* (1955), as stated in Formal Conjectures, problem 830.
-/

namespace ErdosSwarm.Erdos830

open Filter Finset
open _root_.Erdos830 (A)
open _root_.Erdos955 (s)
open ErdosSwarm.Erdos955

/-- Distinct inputs are amicable precisely when each is the other's aliquot sum. -/
theorem isAmicable_iff_aliquot {a b : ℕ} :
    IsAmicable a b ↔ s a = b ∧ s b = a ∧ a ≠ b := by
  rw [isAmicable_iff, sigma_one_eq_s_add, sigma_one_eq_s_add]
  omega

/-- Projecting to the smaller member counts each pair once. Both members must
lie below or at the original cutoff. -/
theorem A_eq_card_aliquot (x : ℝ) :
    A x = (((Icc 1 ⌊x⌋₊).filter fun a =>
      a < s a ∧ s a ≤ ⌊x⌋₊ ∧ s (s a) = a).card : ℝ) := by
  classical
  apply Nat.cast_inj.mpr
  apply card_nbij' Prod.fst (fun a => (a, s a))
  · rintro ⟨a, b⟩ hp
    obtain ⟨hm, hle, ham⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hm
    obtain ⟨rfl, hback, hne⟩ := isAmicable_iff_aliquot.mp ham
    exact mem_filter.mpr ⟨ha, lt_of_le_of_ne hle hne, (mem_Icc.mp hb).2, hback⟩
  · intro a ha
    obtain ⟨hI, hlt, hub, hret⟩ := mem_filter.mp ha
    have hpartner := mem_Icc.mpr ⟨(mem_Icc.mp hI).1.trans hlt.le, hub⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hI, hpartner⟩, hlt.le,
      isAmicable_iff_aliquot.mpr ⟨rfl, hret, hlt.ne⟩⟩
  · rintro ⟨a, b⟩ hp
    exact Prod.ext rfl (isAmicable_iff_aliquot.mp (mem_filter.mp hp).2.2).1
  · intro a _
    rfl

open scoped Classical

/-- The inclusive endpoint of the pair count becomes a strict cutoff for returns. -/
theorem A_le_card_aliquotReturnSet (x : ℝ) :
    A x ≤ (((range (⌊x⌋₊ + 1)).filter (· ∈ aliquotReturnSet 2)).card : ℝ) := by
  rw [A_eq_card_aliquot]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨hI, _, _, hret⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (mem_Icc.mp hI).2, 2, by decide, le_rfl, hret⟩

/-- The number of amicable pairs up to a real cutoff is little-o of that cutoff. -/
theorem A_isLittleO : A =o[atTop] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcut : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hden := (hasDensity_zero_bounded_aliquot_returns 2).eventually_lt_const (half_pos hc)
  filter_upwards [hcut.eventually hden, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hpos : (0 : ℝ) < (⌊x⌋₊ + 1 : ℕ) := by positivity
  rw [partialDensity_eq_filter] at hx
  have hscale : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by
    rw [Nat.cast_add_one]
    linarith [Nat.floor_le hx₀]
  rw [Real.norm_of_nonneg (show 0 ≤ A x from Nat.cast_nonneg _), id_eq, Real.norm_of_nonneg hx₀]
  calc
    A x ≤ _ := A_le_card_aliquotReturnSet x
    _ ≤ c / 2 * ((⌊x⌋₊ + 1 : ℕ) : ℝ) := ((div_lt_iff₀ hpos).mp hx).le
    _ ≤ c / 2 * (2 * x) := mul_le_mul_of_nonneg_left hscale (half_pos hc).le
    _ = c * x := by ring

end ErdosSwarm.Erdos830
