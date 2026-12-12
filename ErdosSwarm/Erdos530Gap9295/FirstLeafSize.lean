import ErdosSwarm.Erdos530Gap9295.Rows
import ErdosSwarm.Erdos530Gap93.FirstLeafSize

/-!
# The first leaf size for the 0.9295 row of Erdős #530

Brief C1 of `PLAN.md`, with the statement of `Plan.lean`: Gap93's `first_leaf_size`
(`Erdos530Gap93/FirstLeafSize.lean`) at `m₀ = 2^240`, `L₁ = firstLevel = 17·2^64` and
`ξ = 1/1024`. Run the ordinary five rules at `L₁` on a container of size at most `193 m`.
Gap103's record bound at density `18/L₁` gives `|F₁| ≤ f₁ m`, so by C0 (`first_error`,
`κ - f₁ ≥ 43/50`) at least `43m/50` target points stay live. If `|F ∪ U| ≥ A m`, take `S` of
`⌈43m/50⌉` live target points and `B` of `⌈m⌉` other live points and pack on `U = S ∪ B`
(P4 with `K = J = 2`, `H = 3√m`). Gap93's census on the subset `U` (`subset_census`) gives
`4 Q₄ ≤ |U| (L₁³ + 8 L₁²)`, and `P₃² ≤ 39 (2m)³ L₁ ≤ (73·2^32 m^{3/2})²`. The Sidon seed has
`V = 0` (`excess_eq_zero_of_sidon`), and the loss of P4 gives `e₀ = |S| + 2D ≤ ξ² M` at
`m ≥ 2^240`. G2 at `θ = ξ` bounds every group by `(5/2)((1 + ξ) m - |S|)`, and the first
exclusion of G2′ (`group_exclusion`, `T(43/50, 1) > 2 + ξ²`) gives `|F ∪ U| < A m`.

Gap93's constant-free lemmas (`subset_census`, `excess_eq_zero_of_sidon`,
`refinement_path`, `fixed_card_le_of_level`) are imported. Gap93's progression cap
`prog_sq_le_cap` is private there, so it is used through `open private`.
Source: `experiments/erdos530/upper-slope2/NOTES.md` §5 (first refinement).
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount progCount_sq_le)
open ErdosSwarm.Erdos530Gap93 (subset_census excess_eq_zero_of_sidon loss4 group excess capA
  IncidencePacking GroupWindow)

open scoped Classical

noncomputable section

open private prog_sq_le_cap from ErdosSwarm.Erdos530Gap93.FirstLeafSize in
/-- C1. The first refinement leaves fewer than `A m` points for a large Sidon target. -/
theorem first_leaf_size (hp : IncidencePacking) (hg : GroupWindow) : FirstLeafSize := by
  intro M hm C I hC hCcard hIC hsid hI P
  obtain ⟨-, -, hκf⟩ := first_error
  have h3 : 3 ≤ firstLevel := by norm_num [firstLevel]
  have hL : (firstLevel : ℝ) = 17 * 2 ^ 64 := by norm_num [firstLevel]
  -- The scale: `m = √M ≥ 2^240` and `t = √m ≥ 2^120`.
  have hm0 : (2 : ℝ) ^ 240 ≤ m M := hm
  have hmpos : 0 < m M := lt_of_lt_of_le (by positivity) hm0
  have hM : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  obtain ⟨t, htt, ht0⟩ : ∃ t : ℝ, t ^ 2 = m M ∧ (2 : ℝ) ^ 120 ≤ t :=
    ⟨Real.sqrt (m M), Real.sq_sqrt hmpos.le,
      Real.le_sqrt_of_sq_le ((by norm_num : ((2 : ℝ) ^ 120) ^ 2 = 2 ^ 240).trans_le hm0)⟩
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  -- The record, the path and the census of the first leaf.
  obtain ⟨-, -, hfol, hsub, -, -⟩ := refinement_path C I firstLevel h3 hIC hsid
  replace hfol : P.follows I := hfol
  replace hsub : P.fixed ∪ P.live ⊆ C := hsub
  have hF : (P.fixed.card : ℝ) ≤ firstFrac * m M := by
    have h18 : (18 : ℝ) ≤ 18 / firstLevel * firstLevel := by rw [hL]; norm_num
    refine le_trans (Erdos530Gap103.fixed_card_le_of_level h3 h18 hIC hsid) ?_
    calc 18 / (firstLevel : ℝ) * C.card ≤ 18 / firstLevel * (193 * m M) := by gcongr
      _ = firstFrac * m M := by rw [firstFrac]; ring
  have hcen : ∀ U ⊆ P.live, (∀ v ∈ U, (U.filter (P.graph.Adj v)).card ≤ firstLevel) ∧
      4 * (edgeFreeQuadruples P.graph U).card ≤
        U.card * (firstLevel ^ 3 + 8 * firstLevel ^ 2) :=
    fun U hU => subset_census C I firstLevel h3 hU
  clear_value P
  -- At least `43 m / 50` target points stay live.
  have hIlo : kappa * m M ≤ I.card := by
    have h1 : kappa * m M ≤ target M := calc
      kappa * m M = (1 - (1 - kappa)) * Real.sqrt M := by ring
      _ ≤ target M := Nat.le_ceil _
    exact h1.trans (by exact_mod_cast hI)
  set Y := I ∩ P.live with hY
  have hYind : P.graph.IsIndepSet (Y : Set ℕ) := hfol.2
  have hIY : (I.card : ℝ) ≤ P.fixed.card + Y.card := by
    have hsubIY : I ⊆ P.fixed ∪ Y := by
      intro a ha
      rcases mem_union.mp (hfol.1 ha) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, h⟩)
    exact_mod_cast (card_le_card hsubIY).trans (card_union_le _ _)
  have hYlo : 43 / 50 * m M ≤ Y.card := by
    nlinarith only [hIY, hIlo, hF, mul_le_mul_of_nonneg_right hκf hmpos.le]
  obtain ⟨S, hSY, hScard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hYlo)
  have hSlo : 43 / 50 * m M ≤ S.card := by rw [hScard]; exact Nat.le_ceil _
  have hShi : (S.card : ℝ) < 43 / 50 * m M + 1 := by
    rw [hScard]; exact Nat.ceil_lt_add_one (by positivity)
  have hSU : S ⊆ P.live := hSY.trans inter_subset_right
  have hSind : P.graph.IsIndepSet (S : Set ℕ) := Set.Pairwise.mono (coe_subset.mpr hSY) hYind
  have hSsid : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hsid (coe_subset.mpr (hSY.trans inter_subset_left))
  -- Suppose the leaf output has at least `A m` points; take `⌈m⌉` outsiders.
  by_contra hbig
  replace hbig := not_lt.mp hbig
  have hout : m M ≤ (P.live \ S).card := by
    have h1 : ((P.fixed ∪ P.live).card : ℝ) ≤ P.fixed.card + P.live.card := by
      exact_mod_cast card_union_le _ _
    have h2 : (P.live.card : ℝ) ≤ (P.live \ S).card + S.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hf : firstFrac ≤ 1 / 1000 := by rw [firstFrac, hL]; norm_num
    have hfm : firstFrac * m M ≤ m M / 1000 := by nlinarith only [hf, hmpos]
    norm_num [capA] at hbig
    linarith
  obtain ⟨B, hBU, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hout)
  have hBlo : m M ≤ B.card := by rw [hBcard]; exact Nat.le_ceil _
  have hBhi : (B.card : ℝ) < m M + 1 := by
    rw [hBcard]; exact Nat.ceil_lt_add_one hmpos.le
  set U := S ∪ B with hU
  have hUlive : U ⊆ P.live := union_subset hSU (hBU.trans sdiff_subset)
  have hBS : Disjoint B S := disjoint_of_subset_left hBU sdiff_disjoint
  have hBUS : B ⊆ U \ S := fun b hb =>
    mem_sdiff.mpr ⟨mem_union_right _ hb, (mem_sdiff.mp (hBU hb)).2⟩
  have hUcard : (U.card : ℝ) ≤ 2 * m M := by
    have : (U.card : ℝ) ≤ S.card + B.card := by exact_mod_cast card_union_le _ _
    linarith
  obtain ⟨hdeg, hQ4⟩ := hcen U hUlive
  -- Incidence packing with `K = J = 2` and `H = 3 √m`.
  have hH : (1 : ℝ) ≤ 3 * t := by linarith [(by norm_num : (1 : ℝ) ≤ 2 ^ 120)]
  have hsep : 2 * (B.card : ℝ) * 2 / (2 - 1) ≤ (3 * t) ^ 2 := by
    rw [mul_pow, htt]; linarith
  obtain ⟨A, g, hmat, hloss⟩ := hp (U := U) (G := P.graph) (L := firstLevel) (K := 2) (J := 2)
    (H := 3 * t) subset_union_left hSind hBUS (Erdos530Gap94.repBound_two_of_sidon hSsid)
    hdeg (by norm_num) hH hsep
  -- The census bounds on `U`.
  have hLC : P.live ⊆ host M := subset_union_right.trans (hsub.trans hC)
  have hQ : ((edgeFreeQuadruples P.graph U).card : ℝ) ≤
      m M / 2 * ((firstLevel : ℝ) ^ 3 + 8 * (firstLevel : ℝ) ^ 2) := by
    have h4 : 4 * ((edgeFreeQuadruples P.graph U).card : ℝ) ≤
        U.card * ((firstLevel : ℝ) ^ 3 + 8 * (firstLevel : ℝ) ^ 2) := by exact_mod_cast hQ4
    have := mul_le_mul_of_nonneg_right hUcard
      (show (0 : ℝ) ≤ (firstLevel : ℝ) ^ 3 + 8 * (firstLevel : ℝ) ^ 2 by positivity)
    linarith
  have hadj : ((adjacentPairs P.graph U).card : ℝ) ≤ 2 * m M * firstLevel := by
    have h1 : (adjacentPairs P.graph U).card ≤ U.card * firstLevel := calc
      _ = ∑ v ∈ U, (U.filter (P.graph.Adj v)).card := by
        simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]
      _ ≤ ∑ _ ∈ U, firstLevel := sum_le_sum hdeg
      _ = _ := by simp
    calc ((adjacentPairs P.graph U).card : ℝ) ≤ U.card * firstLevel := by exact_mod_cast h1
      _ ≤ _ := by gcongr
  have hprog : (progCount U : ℝ) ≤ 73 * 2 ^ 32 * t ^ 3 := by
    have hP2 := prog_sq_le_cap (hUlive.trans hLC) hUcard (by rw [hL]; norm_num)
      (by rw [hL]; nlinarith only [hm0]) hadj
      (hQ.trans (by rw [hL]; nlinarith only [hmpos]))
    have h2 : 39 * (2 * m M) ^ 3 * (firstLevel : ℝ) ≤ (73 * 2 ^ 32 * t ^ 3) ^ 2 := by
      rw [← htt, hL]
      have : (0 : ℝ) ≤ (t ^ 2) ^ 3 := by positivity
      nlinarith only [this]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp
      (hP2.trans h2)
  -- The error `e₀ M = |S| + 2V + 2D` is at most `ξ² M`.
  have hex := excess_eq_zero_of_sidon M hSsid
  set D : ℝ := (((B ×ˢ S) \ A).card : ℝ) with hD
  have hE : (S.card : ℝ) + 2 * excess M S + 2 * D ≤ xi ^ 2 * M := by
    rw [hex, hM, ← htt]
    have hn0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hn : (B.card : ℝ) ≤ 33 / 32 * t ^ 2 := by
      rw [htt]; linarith [(by norm_num : (2 : ℝ) ^ 240 ≥ 32)]
    have hS1 : (S.card : ℝ) ≤ t ^ 2 := by
      rw [htt]; linarith [(by norm_num : (2 : ℝ) ^ 240 ≥ 50)]
    have hT1 : 2 * 2 ^ 2 * (B.card : ℝ) ^ 2 * 2 / (3 * t) ≤ 6 * t ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hn0 hn 2
      nlinarith only [this]
    have hT2 : (B.card : ℝ) * firstLevel * (1 + 300 * 2 + 2 * (3 * t)) ≤ 2 ^ 71 * t ^ 3 := by
      rw [hL]
      have h601 : (601 : ℝ) ≤ t := le_trans (by norm_num) ht0
      have h1 := mul_le_mul hn (show 1 + 300 * 2 + 2 * (3 * t) ≤ 7 * t by linarith)
        (by positivity) (by positivity)
      have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
      nlinarith only [h1, ht3]
    have hT4 : 100 * ((edgeFreeQuadruples P.graph U).card : ℝ) ≤
        50 * ((17 * 2 ^ 64 : ℝ) ^ 3 + 8 * (17 * 2 ^ 64) ^ 2) * t ^ 2 := by
      rw [← hL, htt]; linarith
    have hloss' : D ≤ 6 * t ^ 3 + 2 ^ 71 * t ^ 3 + 48 * (73 * 2 ^ 32 * t ^ 3) +
        50 * ((17 * 2 ^ 64 : ℝ) ^ 3 + 8 * (17 * 2 ^ 64) ^ 2) * t ^ 2 := by
      refine hloss.trans ?_
      unfold loss4
      linarith
    have h3' : 2 ^ 120 * t ^ 3 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right ht0 (show (0 : ℝ) ≤ t ^ 3 by positivity)
      linarith [show t * t ^ 3 = t ^ 4 by ring]
    have h2' : 2 ^ 240 * t ^ 2 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right (htt ▸ hm0) (show (0 : ℝ) ≤ t ^ 2 by positivity)
      linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
    have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
    have ht2 : (0 : ℝ) ≤ t ^ 2 := by positivity
    rw [show ((t ^ 2) ^ 2 : ℝ) = t ^ 4 by ring]
    norm_num [xi] at hloss' ⊢
    linarith
  -- G2 at `θ = ξ` bounds every group by `(5/2) ((1 + ξ) m - |S|)`.
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by rw [hM]; positivity
    exact_mod_cast this
  obtain ⟨hg1, hg2⟩ := hg hMpos (hSU.trans hLC) ((hBU.trans sdiff_subset).trans hLC) hBS hmat
  have hxi : (0 : ℝ) < xi := by norm_num [xi]
  have hgrp : ∀ τ : Bool × ℤ, ((group S B g τ).card : ℝ) ≤ 5 / 2 * ((1 + xi) * m M - S.card) := by
    intro τ
    have h1 := hg1 τ xi hxi
    have hfrac : (S.card + 2 * excess M S + 2 * D) / (xi * M) ≤ xi := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hE]
    have h2 : ((S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g τ).card) ^ 2 ≤
        ((1 + xi) * m M) ^ 2 := by
      calc _ ≤ (1 + xi) * M * (1 + (S.card + 2 * excess M S + 2 * D) / (xi * M)) := h1
        _ ≤ (1 + xi) * M * (1 + xi) := by gcongr
        _ = _ := by rw [hM]; ring
    have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hg0 : (0 : ℝ) ≤ (group S B g τ).card := Nat.cast_nonneg _
    have h3 := (pow_le_pow_iff_left₀ (by nlinarith only [hs2, hg0, Nat.cast_nonneg (α := ℝ) S.card])
      (by positivity) (by norm_num)).mp h2
    nlinarith only [h3, hs2, hg0]
  have h4 := hg2 _ hgrp
  -- The exclusion (2) at `x ≥ 43/50`, `b' ≥ 1`: G2′'s `T(43/50, 1) > 2 + ξ²`.
  have hT := group_exclusion.1
  unfold groupT at hT
  rw [hex] at h4 hE
  have hX : (4.5 * 43 / 50 - 5 / 2 * (1 + xi)) * m M ≤ 4.5 * S.card - 5 / 2 * (1 + xi) * m M := by
    nlinarith only [hSlo]
  have hX0 : (0 : ℝ) ≤ 4.5 * S.card - 5 / 2 * (1 + xi) * m M := by
    refine le_trans ?_ hX
    norm_num [xi]
  have hb := mul_le_mul_of_nonneg_right hBlo hX0
  have hs := mul_le_mul hSlo hSlo (by positivity) (Nat.cast_nonneg _)
  have hXm := mul_le_mul_of_nonneg_left hX hmpos.le
  have hm2 : 0 < m M * m M := mul_pos hmpos hmpos
  rw [hM] at h4 hE
  simp only [xi] at h4 hE hXm hb hT
  linarith only [h4, hE, hXm, hb, hs, hm2, hT]

end

end ErdosSwarm.Erdos530Gap9295
