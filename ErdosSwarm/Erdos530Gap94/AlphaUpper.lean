import ErdosSwarm.Erdos530Gap94.Census
import ErdosSwarm.Erdos530Gap78.Assembly
import ErdosSwarm.Erdos530Gap78.GraphSize

/-!
# Independence number of a terminal leaf for the 47/50 bound in Erdős #530

This is W1 of `PLAN.md`, used in the finite-width argument of
`experiments/erdos530/upper-slope/NOTES.md` §5. Every additive quadruple of an
independent set is edge-free, so the terminal census bounds the quadruples of a
maximum independent set by `4m L³ ≤ 32 m w⁶`. With at most `4m` elements, the set
fits the budget `50 m^(7/4) = 50 m w¹²` of the interval estimate in
`Erdos530Gap/Interval.lean`. Its relative error `52 m^(-1/8) = 52 / w²` is below
`eta / 2` once `w ≥ 2^14`.
The Sidon container argument originates in
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves)
open ErdosSwarm.Erdos530Gap78 (exists_indep_card_eq additiveQuadruples_subset_edgeFree)

noncomputable section

def alpha (P : Leaf) : ℕ := (P.graph.induce (P.live : Set ℕ)).indepNum

def AlphaUpper : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), (alpha P : ℝ) ≤ (1 + eta / 2) * m M

/-- The last level meets the hypotheses of the terminal census with cap `4 * m M`. -/
theorem lastLevel_bounds {M : ℕ} (hm : LargeHost M) :
    12 ≤ lastLevel M ∧ (lastLevel M : ℝ) ≤ 2 * w M ^ 2 ∧
      16 * (lastLevel M : ℝ) ^ 2 ≤ 4 * m M := by
  obtain ⟨hcut, hscale⟩ := scale_facts hm
  have hw : 16 ≤ w M := (by norm_num : (16 : ℝ) ≤ 2 ^ 14).trans hcut
  have hw2 : 256 ≤ w M ^ 2 := by nlinarith only [hw]
  have hlo : 3 * w M ^ 2 / 2 ≤ (lastLevel M : ℝ) := Nat.le_ceil _
  have hhi : (lastLevel M : ℝ) < 3 * w M ^ 2 / 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL2 : (lastLevel M : ℝ) ≤ 2 * w M ^ 2 := by linarith only [hhi, hw2]
  refine ⟨by exact_mod_cast (show (12 : ℝ) ≤ lastLevel M by linarith only [hlo, hw2]), hL2, ?_⟩
  have h12 : (16 : ℝ) ≤ w M ^ 12 :=
    calc (16 : ℝ) ≤ 16 ^ 12 := by norm_num
      _ ≤ w M ^ 12 := pow_le_pow_left₀ (by norm_num) hw 12
  have hL0 : (0 : ℝ) ≤ lastLevel M := Nat.cast_nonneg _
  have hw4 : (0 : ℝ) ≤ w M ^ 4 := by positivity
  calc 16 * (lastLevel M : ℝ) ^ 2 ≤ 16 * (2 * w M ^ 2) ^ 2 := by gcongr
    _ = 4 * (16 * w M ^ 4) := by ring
    _ ≤ 4 * (w M ^ 12 * w M ^ 4) := by gcongr
    _ = 4 * m M := by rw [← hscale]; ring

/-- The two powers of `m` in the interval estimate, as integer powers of `w`. -/
theorem interval_powers (M : ℕ) :
    m M ^ (7 / 4 : ℝ) = w M ^ 28 ∧ m M ^ (-(1 / 8 : ℝ)) = (w M ^ 2)⁻¹ := by
  constructor
  · rw [w, ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    norm_num
  · rw [Real.rpow_neg (Real.sqrt_nonneg _), w, ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    norm_num

/-- W1. The census bounds the additive quadruples of a maximum independent set of
a terminal leaf. The interval estimate then gives `α ≤ (1 + 52 / w²) m ≤ (1 + η/2) m`. -/
theorem alpha_upper (hc : Census) : AlphaUpper := by
  intro M hm C hC hcard P hP
  obtain ⟨hcut, hscale⟩ := scale_facts hm
  obtain ⟨hL12, hL2, hL16⟩ := lastLevel_bounds hm
  obtain ⟨hsub, -, hquad, -⟩ := hc hC hcard hL12 hL16 P hP
  obtain ⟨J, hJU, hind, hJcard⟩ := exists_indep_card_eq P.graph P.live
  obtain ⟨h74, h18⟩ := interval_powers M
  have hJC : J ⊆ C := hJU.trans (subset_union_right.trans hsub)
  have hw : 16 ≤ w M := (by norm_num : (16 : ℝ) ≤ 2 ^ 14).trans hcut
  have hw0 : 0 < w M := by linarith only [hw]
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have hJ : (J.card : ℝ) ≤ 4 * m M := (Nat.cast_le.mpr (card_le_card hJC)).trans hcard
  have hQ : ((additiveQuadruples J).card : ℝ) ≤ 4 * m M * (2 * w M ^ 2) ^ 3 := calc
    _ ≤ ((edgeFreeQuadruples P.graph P.live).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (additiveQuadruples_subset_edgeFree P.graph hJU hind))
    _ ≤ 4 * m M * (lastLevel M : ℝ) ^ 3 := hquad
    _ ≤ _ := by gcongr
  have h6 : (2 : ℝ) ≤ w M ^ 6 :=
    calc (2 : ℝ) ≤ 16 ^ 6 := by norm_num
      _ ≤ w M ^ 6 := pow_le_pow_left₀ (by norm_num) hw 6
  have hfew : (J.card : ℝ) + 3 * (additiveQuadruples J).card ≤ 50 * Real.sqrt M ^ (7 / 4 : ℝ) := by
    change _ ≤ 50 * m M ^ (7 / 4 : ℝ)
    rw [h74, show w M ^ 28 = m M * w M ^ 12 by rw [← hscale]; ring]
    have hmw : 0 ≤ m M * w M ^ 6 := by positivity
    have hsix : m M ≤ m M * w M ^ 6 := le_mul_of_one_le_right hm0 (by linarith only [h6])
    calc (J.card : ℝ) + 3 * (additiveQuadruples J).card
        ≤ 4 * m M + 3 * (4 * m M * (2 * w M ^ 2) ^ 3) := by linarith only [hJ, hQ]
      _ = 4 * m M + 96 * (m M * w M ^ 6) := by ring
      _ ≤ 50 * (m M * w M ^ 6) * 2 := by linarith only [hsix]
      _ ≤ 50 * (m M * w M ^ 6) * w M ^ 6 := by gcongr
      _ = 50 * (m M * w M ^ 12) := by ring
  have hint := card_le_of_few_additiveQuadruples (hJC.trans hC) hfew
  change (J.card : ℝ) ≤ (1 + 52 * m M ^ (-(1 / 8 : ℝ))) * m M at hint
  rw [h18] at hint
  have hw2 : (2 : ℝ) ^ 28 ≤ w M ^ 2 := by
    calc (2 : ℝ) ^ 28 = (2 ^ 14) ^ 2 := by norm_num
      _ ≤ w M ^ 2 := pow_le_pow_left₀ (by norm_num) hcut 2
  have herr : 52 * (w M ^ 2)⁻¹ ≤ eta / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), eta]
    linarith only [hw2]
  unfold alpha
  rw [← hJcard]
  calc (J.card : ℝ) ≤ (1 + 52 * (w M ^ 2)⁻¹) * m M := hint
    _ ≤ (1 + eta / 2) * m M := by gcongr

end

end ErdosSwarm.Erdos530Gap94
