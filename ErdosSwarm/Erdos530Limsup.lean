import ErdosSwarm.Erdos530Gap75.Main75
import ErdosSwarm.Erdos530Gap78.Main78
import ErdosSwarm.Erdos530Gap93.Final93
import ErdosSwarm.Erdos530Gap94.Main94

/-!
# An upper bound for the limsup in Erdős #530

Phal and Gemini deduce a limsup bound for `ℓ(N) / √N` from their eventual bound on
`ℓ(N)` (Corollary 1.2). Here the same implication applies to any coefficient `c`,
including `77 / 78` from `Erdos530Gap78.visible_gap_78`, `74 / 75` from
`Erdos530Gap75.visible_gap_75_720`, `24 / 25` from `Erdos530Gap96.visible_gap_96`,
and `47 / 50` from `Erdos530Gap94.visible_gap_94`.
For `N ≥ 2^332`, `Erdos530Gap93.Final93.visible_gap_93` supplies the coefficient `93 / 100`.
-/

namespace ErdosSwarm.Erdos530Limsup

open Filter

/-- An eventual upper bound `ℓ(N) < c √N` bounds the limsup of the normalized sequence. -/
theorem limsup_ell_div_sqrt_le_of_gap {c : ℝ} {N₀ : ℕ}
    (h : ∀ N : ℕ, N₀ ≤ N → (Erdos530FC.ell N : ℝ) < c * Real.sqrt N) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ c := by
  apply limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun N =>
      div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0 : ℕ)] with N hN₀ hN
    have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    exact (div_le_iff₀ hsqrt).mpr (h N hN₀).le

/-- The unconditional `77 / 78` upper bound for the limsup of `ℓ(N) / √N`. -/
theorem limsup_ell_div_sqrt_le :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 77 / 78 :=
  limsup_ell_div_sqrt_le_of_gap Erdos530Gap78.visible_gap_78

/-- The unconditional `74 / 75` upper bound for the limsup of `ℓ(N) / √N`. -/
theorem limsup_ell_div_sqrt_le_74_75 :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 74 / 75 :=
  limsup_ell_div_sqrt_le_of_gap Erdos530Gap75.visible_gap_75_720

/-- The unconditional `24 / 25` upper bound for the limsup of `ℓ(N) / √N`. -/
theorem limsup_ell_div_sqrt_le_24_25 :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 24 / 25 :=
  limsup_ell_div_sqrt_le_of_gap Erdos530Gap96.visible_gap_96

/-- The unconditional `47 / 50` upper bound for the limsup of `ℓ(N) / √N`. -/
theorem limsup_ell_div_sqrt_le_47_50 :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 47 / 50 :=
  limsup_ell_div_sqrt_le_of_gap Erdos530Gap94.visible_gap_94

/-- The unconditional `93 / 100` upper bound for the limsup of `ℓ(N) / √N`. -/
theorem limsup_ell_div_sqrt_le_93_100 :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 93 / 100 :=
  limsup_ell_div_sqrt_le_of_gap Erdos530Gap93.Final93.visible_gap_93

end ErdosSwarm.Erdos530Limsup
