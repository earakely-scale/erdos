import ErdosSwarm.Erdos28Tail
import ErdosSwarm.Erdos28WeakTail
import ErdosSwarm.WeakSidonTuran

/-!
# Four ordered representations for Erdős Problem 28

An eventual upper bound of three ordered representations gives a weak Sidon tail
(`isWeakSidon_tail_of_sumRep_le_three`), so the weak Sidon interval estimate
(`weak_sidon_card_le_sqrt_add`) bounds each initial segment. For a cofinite additive basis,
counting unordered pairs in the initial segment up to a fourth power rules this out.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset

/-- Apply the weak Sidon interval bound above `M`. At most `M + 1` elements lie at or below
`M`, including the possible element zero. -/
theorem initialSegment_le_of_sumRep_le_three {A : Set ℕ} {M : ℕ}
    (h : ∀ n ≥ M, sumRep A n ≤ 3) (N : ℕ) (hN : 1 ≤ N) :
    ((A ∩ Set.Iic N).ncard : ℝ) ≤
      Real.sqrt N + 3 * (N : ℝ) ^ (4⁻¹ : ℝ) + (M : ℝ) + 7 := by
  classical
  let S := (Ioc M N).filter (· ∈ A)
  have mem_S {n : ℕ} : n ∈ S ↔ (M < n ∧ n ≤ N) ∧ n ∈ A := by simp [S]
  have hinterval : S ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨⟨hMn, hnN⟩, _⟩ := mem_S.mp hn
    exact mem_Icc.mpr ⟨by omega, hnN⟩
  have hweak : IsWeakSidon (S : Set ℕ) := by
    apply IsWeakSidon.subset (isWeakSidon_tail_of_sumRep_le_three h)
    intro n hn
    obtain ⟨⟨hMn, _⟩, hnA⟩ := mem_S.mp hn
    exact ⟨hnA, hMn.le⟩
  have hcover : A ∩ Set.Iic N ⊆ Set.Iic M ∪ (S : Set ℕ) := by
    rintro n ⟨hnA, hnN⟩
    rcases le_or_gt n M with hnM | hMn
    · exact Or.inl hnM
    · exact Or.inr (mem_S.mpr ⟨⟨hMn, hnN⟩, hnA⟩)
  have hcount := (Set.ncard_le_ncard hcover ((Set.finite_Iic M).union S.finite_toSet)).trans
    (Set.ncard_union_le _ _)
  simp only [Set.ncard_Iic_nat, Set.ncard_coe_finset] at hcount
  have hcount_real : ((A ∩ Set.Iic N).ncard : ℝ) ≤ M + 1 + (S.card : ℝ) := by
    exact_mod_cast hcount
  linarith [weak_sidon_card_le_sqrt_add hN hinterval hweak]

open Filter
open scoped Pointwise

/-- A cofinite additive basis has arbitrarily large sums with at least four
ordered representations. -/
theorem four_le_limsup_sumRep (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    4 ≤ limsup (fun n : ℕ ↦ (sumRep A n : ℕ∞)) atTop := by
  apply le_limsup_of_frequently_le'
  rw [frequently_atTop]
  intro M
  by_contra! hsmall
  have hthree (n : ℕ) (hn : M ≤ n) : sumRep A n ≤ 3 := by
    have hlt : sumRep A n < 4 := by exact_mod_cast hsmall n hn
    omega
  let e := (A + A)ᶜ.ncard
  let q := M + e + 16
  let m := (A ∩ Set.Iic (q ^ 4)).ncard
  let b := q ^ 2 + 3 * q + M + 7
  -- At the fourth power the two root terms in the weak Sidon estimate are integers.
  have hq : 0 < q := by
    dsimp only [q]
    omega
  have hupper := initialSegment_le_of_sumRep_le_three hthree (q ^ 4) (pow_pos hq 4)
  have hsqrt : Real.sqrt ((q ^ 4 : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (q : ℝ) ^ 4 = ((q : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hquarter : ((q ^ 4 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) = q := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [hsqrt, hquarter] at hupper
  have hm : m ≤ b := by exact_mod_cast hupper
  -- Covering the initial segment requires more unordered pairs than this bound permits.
  have hcount : q ^ 4 + 1 ≤ (m + 1) * m / 2 + e := by
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel] using
      initialSegment_choose_bound A h (q ^ 4)
  have hpairs : (m + 1) * m ≤ (b + 1) * b := Nat.mul_le_mul (Nat.succ_le_succ hm) hm
  have hgap : (b + 1) * b + 2 * e < 2 * (q ^ 4 + 1) := by
    -- The expanded difference has nonnegative coefficients and a positive constant.
    dsimp only [b, q]
    zify
    rw [← sub_pos]
    ring_nf
    positivity
  omega

end ErdosSwarm.Erdos28
