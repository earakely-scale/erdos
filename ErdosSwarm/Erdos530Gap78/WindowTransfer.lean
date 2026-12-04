import ErdosSwarm.Erdos530Gap78.WindowSignedComparison
import ErdosSwarm.Erdos530Gap78.WindowMargin
import ErdosSwarm.Erdos530Gap78.Selection

/-!
# The uniform window transfer (12) (Erdős #530, brief B3d)

`windowTransfer_holds : WindowTransfer`, the statement (12) of
`experiments/erdos530/upper-deletion-constant/NOTES.md` §4 that `Selection.lean` (brief B3e)
takes as a hypothesis: for an independent seed `S ⊆ U` of size `⌈(1 − λ)m⌉` in a refined
graph and every `x ∈ U ∖ S` of the left half,
`F_x − Q₀/b₀ > (48 + g_*/100) λ m`.

It combines

* `WindowSigned.window_comparison_signed` (the discrete-to-integral comparison with the
  signed count `Q₀`, for a seed of small excess multiplicity),
* `excess_le` (an independent seed of a refined graph has excess multiplicity at most
  `34 m^(47/32)`, far below `λ² M / (2·10¹⁴)` for `m ≥ 2^256`, `λ ≥ 4·10⁻⁶`), and
* `WindowMargin.row_margin_100` (the row certificate with allowance `r = 1/100`).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples)
open WindowSigned

noncomputable section

/-- The excess multiplicity of an independent seed of a refined graph: from
`∑ (r_S − 1)₊ ≤ 2(|S| + 3 e(S))`, `e(S) ≤ Q₄` and the quadruple count of the census. -/
theorem excess_le {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ} {lam : ℝ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (hlam0 : 4 / 10 ^ 6 ≤ lam)
    (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) :
    2 * 10 ^ 14 * (excess M S : ℝ) ≤ lam ^ 2 * M := by
  obtain ⟨ht, h32, -, -, -, hL⟩ := root_facts hm
  have hM' : (M : ℝ) = Real.sqrt M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  generalize Real.sqrt M = m at hm hn hquads ht h32 hL hM'
  generalize m ^ (1 / 32 : ℝ) = t at ht h32 hL
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hT1 : excess M S ≤ 2 * (S.card + 3 * (additiveQuadruples S).card) := by
    unfold excess
    exact (sum_le_sum fun d _ => Nat.le_self_pow two_ne_zero _).trans
      (sum_sub_one_sq_differenceStarts_le S M)
  have heS := card_le_card (additiveQuadruples_subset_edgeFree G hSU hind)
  have hSc := card_le_card hSU
  have hT1r : (excess M S : ℝ) ≤ 2 * (U.card + 3 * (edgeFreeQuadruples G U).card) := by
    have : excess M S ≤ 2 * (U.card + 3 * (edgeFreeQuadruples G U).card) := by omega
    exact_mod_cast this
  generalize ((edgeFreeQuadruples G U).card : ℝ) = q at hquads hT1r
  generalize (U.card : ℝ) = u at hn hT1r
  generalize (excess M S : ℝ) = e at hT1r ⊢
  have hL0 : (0 : ℝ) ≤ (level532 m : ℝ) := Nat.cast_nonneg _
  generalize ((level532 m : ℕ) : ℝ) = L at hquads hL hL0
  have hL3 : L ^ 3 ≤ 8 * t ^ 15 := by
    calc L ^ 3 ≤ (2 * t ^ 5) ^ 3 := pow_le_pow_left₀ hL0 hL 3
      _ = _ := by ring
  have hL2 : L ^ 2 ≤ 4 * t ^ 10 := by
    calc L ^ 2 ≤ (2 * t ^ 5) ^ 2 := pow_le_pow_left₀ hL0 hL 2
      _ = _ := by ring
  have ht5 : (16 : ℝ) ≤ t ^ 5 := by
    calc (16 : ℝ) ≤ (2 ^ 8) ^ 5 := by norm_num
      _ ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht 5
  have ht17 : (2 : ℝ) ^ 136 ≤ t ^ 17 := by
    calc (2 : ℝ) ^ 136 = (2 ^ 8) ^ 17 := by norm_num
      _ ≤ t ^ 17 := pow_le_pow_left₀ (by norm_num) ht 17
  have h42 : 16 * t ^ 42 ≤ t ^ 47 := by
    calc 16 * t ^ 42 = t ^ 42 * 16 := by ring
      _ ≤ t ^ 42 * t ^ 5 := mul_le_mul_of_nonneg_left ht5 (by positivity)
      _ = t ^ 47 := by ring
  have h3247 : t ^ 32 ≤ t ^ 47 := pow_le_pow_right₀ ht1 (by norm_num)
  have hq : q ≤ 5 * t ^ 47 := by
    have h1 : 2 * m * (L ^ 3 + 8 * L ^ 2) ≤ 2 * m * (8 * t ^ 15 + 8 * (4 * t ^ 10)) := by
      have hm0 : (0 : ℝ) ≤ 2 * m := by linarith [le_trans (by norm_num : (0 : ℝ) ≤ 2 ^ 256) hm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hL3, hL2]) hm0
    have e1 : 2 * m * (8 * t ^ 15 + 8 * (4 * t ^ 10)) = 16 * t ^ 47 + 64 * t ^ 42 := by
      rw [h32]; ring
    linarith only [hquads, h1, e1, h42]
  have he : e ≤ 34 * t ^ 47 := by
    have hu : u ≤ 2 * t ^ 47 := by
      rw [h32] at hn
      linarith only [hn, h3247]
    linarith only [hT1r, hq, hu]
  have hM64 : (M : ℝ) = t ^ 47 * t ^ 17 := by
    rw [hM', h32]; ring
  have hlam2 : (4 / 10 ^ 6 : ℝ) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by norm_num) hlam0 2
  have ht47 : (0 : ℝ) ≤ t ^ 47 := by positivity
  calc 2 * 10 ^ 14 * e ≤ 2 * 10 ^ 14 * (34 * t ^ 47) := by linarith only [he]
    _ = (2 * 10 ^ 14 * 34) * t ^ 47 := by ring
    _ ≤ ((4 / 10 ^ 6) ^ 2 * 2 ^ 136) * t ^ 47 :=
        mul_le_mul_of_nonneg_right (by norm_num) ht47
    _ = (4 / 10 ^ 6) ^ 2 * (t ^ 47 * 2 ^ 136) := by ring
    _ ≤ (4 / 10 ^ 6) ^ 2 * (t ^ 47 * t ^ 17) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht17 ht47) (by norm_num)
    _ ≤ lam ^ 2 * (t ^ 47 * t ^ 17) :=
        mul_le_mul_of_nonneg_right hlam2 (by positivity)
    _ = lam ^ 2 * M := by rw [hM64]

/-- **(12), brief B3d.** The uniform window transfer with signed multiplicities, at the row
`R = 100`, `s = 48` with allowance `r = 1/100`. -/
theorem windowTransfer_holds : WindowTransfer := by
  intro M U S G lam x hm hU hn hedges hquads hlam0 hlam1 hSU hind hk hx hleft
  have hlam : 0 < lam := lt_of_lt_of_le (by norm_num) hlam0
  have hm0 : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hm
  have hlam2 : (4 / 10 ^ 6 : ℝ) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by norm_num) hlam0 2
  have hscale : (10 : ℝ) ^ 14 ≤ Real.sqrt M * lam ^ 2 := by
    calc (10 : ℝ) ^ 14 ≤ 2 ^ 256 * (4 / 10 ^ 6) ^ 2 := by norm_num
      _ ≤ Real.sqrt M * lam ^ 2 := mul_le_mul hm hlam2 (by positivity) hm0.le
  have hm' : 10 ^ 14 / lam ^ 2 ≤ Real.sqrt M := (div_le_iff₀ (sq_pos_of_pos hlam)).mpr hscale
  have hS : S ⊆ host M := hSU.trans hU
  have hexc := excess_le hm hn hquads hlam0 hSU hind
  have hcomp := window_comparison_signed (x := x) hlam hlam1 hm' hS hk hexc
  have hlamm : 1 ≤ lam * Real.sqrt M := by
    have hsq : lam ^ 2 ≤ lam := by
      nlinarith only [mul_nonneg hlam.le (show 0 ≤ 1 - lam by linarith)]
    linarith only [hscale, mul_le_mul_of_nonneg_left hsq hm0.le]
  have hlo : 1 - lam ≤ S.card / Real.sqrt M := (le_div_iff₀ hm0).mpr (hk ▸ Nat.le_ceil _)
  have hhi : (S.card : ℝ) / Real.sqrt M ≤ 1 := by
    have hc : (S.card : ℝ) < (1 - lam) * Real.sqrt M + 1 :=
      hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by linarith) hm0.le)
    exact (div_le_iff₀ hm0).mpr (by linarith only [hc, hlamm])
  have hx1 := (mem_Icc.mp (hU (mem_sdiff.mp hx).1)).1
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hz : 0 ≤ Row.position M x := div_nonneg (by linarith) hMr.le
  have hz' : Row.position M x ≤ 1 / 2 := by
    unfold Row.position
    rw [div_le_iff₀ hMr]
    have : (2 : ℝ) * x ≤ M + 1 := by exact_mod_cast hleft
    linarith
  have hmargin := WindowMargin.row_margin_100 hlam hlam1 hlo hhi hz hz'
  exact (lt_div_iff₀ (mul_pos hlam hm0)).mp (hmargin.trans_le hcomp)

/-- **Brief B3, unconditional.** Theorem 5 (7) of `upper-deletion-constant/NOTES.md`:
`α(G) ≥ (1 − λ)m` forces `|U| < (1 + 96λ)m`, from B3a–B3e. -/
theorem graphSize96_holds : GraphSize96 :=
  graph_size_96_of_transfer windowTransfer_holds

end

end ErdosSwarm.Erdos530Gap78
