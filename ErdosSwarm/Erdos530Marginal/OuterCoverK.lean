import ErdosSwarm.Erdos530Marginal.OuterCover

/-!
# S2: the outer cover at any target density (Erdős #530, marginal plan)

`OuterCover.outer_cover_of_host` is row-locked: target density `1024/10⁴`, seed density
`1/10` and cap `24`. This module proves the cover for any target density `κ`, any seed
density `σ` with `0 < σ < κ` and any cap `A` with `σ (A − σ − 1) > 2`, eventually in `M`.
For `σ ≤ 1` the margin follows from `σ (A − 2) > 2` (`outer_cover_eventually'`), and every
`σ > 0` meets it once `A` is large. Write `m = √M` and `x = w M = m^(1/16)`.

* K1 is `OuterCover.first_cover_ge` (any target size at least `firstSize M = ⌈x^14⌉`).
  The target `⌈κ m⌉` is at least `firstSize M` once `κ x² ≥ 1`.
* K2 `outer_leaf_size`: at the first level, the leaf output of a Sidon target of size at
  least `⌈κ m⌉` has fewer than `A m` points. The record has at most `72 x^14` points, so the
  live target keeps `σ m` points once `(κ − σ) x² ≥ 72`. If the output had `A m` points,
  take `|S| = ⌈σ m⌉` live target points and `|B| = ⌈(A − σ − 1) m⌉` outsiders. Distance
  packing with `J = 2` and `H = x^10` keeps all but `loss < lossConst σ A · x^30` incidences
  of `B × S`, and each kept distance occurs at most twice, so
  `σ (A − σ − 1) M ≤ |B||S| < 2M + lossConst σ A · x^30`, false once
  `lossConst σ A < (σ (A − σ − 1) − 2) x²`.
* K3 `outer_cover_eventually`: the union of the narrow leaf outputs over the first
  containers. The log count is Gap94's `outerCost M = firstCost M + 72 m/x² (1 + log m / 4)`,
  which does not depend on `κ`, `σ` or `A`; `outerCost_div_sqrt_tendsto` shows
  `outerCost M / √M → 0` (it is at most `1262 / x`).

`OuterCover.lean` is unchanged.
-/

namespace ErdosSwarm.Erdos530Marginal.OuterCoverK

open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves)
open ErdosSwarm.Erdos530Gap96 (progCount)
open ErdosSwarm.Erdos530Gap94 (Cover w firstSize firstCost firstLevel outerCost scale_facts
  first_scale terminal_census mapped_packing card_matched_le repBound_two_of_sidon loss
  first_leaf_count)
open scoped Classical Topology

noncomputable section

/-- The constant in the packing loss bound `loss ≤ lossConst σ A · x^30` of K2. -/
def lossConst (σ A : ℝ) : ℝ := 16 * (A - σ) ^ 2 * (σ + 1) + 1218 * (A - σ) + 12480

set_option maxHeartbeats 800000 in
/-- K2 at target density `κ`, seed density `σ` and cap `A`, for one host with `m ≥ 2^512`
and `x = w M` past the three thresholds. At the first level, the leaf output of a Sidon
target of size at least `⌈κ m⌉` in a first container has fewer than `A m` points. -/
theorem outer_leaf_size {M : ℕ} {κ σ A : ℝ} (hσ : 0 < σ) (hA : 2 < σ * (A - σ - 1))
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (h72 : 72 ≤ (κ - σ) * w M ^ 2)
    (h4 : 4 * (A - σ) ≤ w M ^ 4) (hK : lossConst σ A < (σ * (A - σ - 1) - 2) * w M ^ 2)
    {C I : Finset ℕ} (hC : C ⊆ host M) (hCcard : (C.card : ℝ) ≤ 6 * w M ^ 18) (hIC : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) (hI : seedSize M (1 - κ) ≤ I.card) :
    let P := (follow C (firstLevel M) I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < A * Real.sqrt M := by
  intro P
  have hm94 : Erdos530Gap94.LargeHost M :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hm
  obtain ⟨_, hwm⟩ := scale_facts hm94
  have hwm' : Real.sqrt (M : ℝ) = w M ^ 16 := hwm.symm
  have hw : (2 : ℝ) ^ 32 ≤ w M := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    change ((2 : ℝ) ^ 32) ^ 16 ≤ w M ^ 16
    rw [hwm, ← pow_mul]
    exact hm
  -- `2^512` is above Lean's exponent threshold, so keep it out of `linarith`'s context.
  clear hm
  set x := w M with hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hw
  have hx0 : (0 : ℝ) < x := by linarith
  have hx2 : (2 : ℝ) ^ 64 ≤ x ^ 2 := by
    calc (2 : ℝ) ^ 64 = ((2 : ℝ) ^ 32) ^ 2 := by norm_num
      _ ≤ x ^ 2 := by gcongr
  have hx4 : (2 : ℝ) ^ 128 ≤ x ^ 4 := by
    calc (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 := by norm_num
      _ ≤ (x ^ 2) ^ 2 := by gcongr
      _ = x ^ 4 := by ring
  have hMx : (M : ℝ) = x ^ 32 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg M), hwm']
    ring
  -- The first level `L = ⌈3 x^4 / 2⌉`.
  set L := firstLevel M with hLdef
  have hLlo : 3 * x ^ 4 / 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hLhi : (L : ℝ) ≤ 2 * x ^ 4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * x ^ 4 / 2 by positivity)
    change (L : ℝ) < _ at this
    linarith
  have hL12 : 12 ≤ L := by
    have : (12 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have h3 : 3 ≤ L := by omega
  -- The census at cap `6 x^18`.
  have hscale : 16 * (L : ℝ) ^ 2 ≤ 6 * x ^ 18 := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h11 : (11 : ℝ) ≤ x ^ 10 :=
      le_trans (by norm_num) (le_trans hw (le_self_pow₀ hx1 (by norm_num)))
    have h8 := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ x ^ 8 by positivity)
    calc 16 * (L : ℝ) ^ 2 ≤ 16 * (2 * x ^ 4) ^ 2 := by gcongr
      _ = 64 * x ^ 8 := by ring
      _ ≤ 6 * (x ^ 8 * x ^ 10) := by linarith [show (0 : ℝ) ≤ x ^ 8 by positivity]
      _ = 6 * x ^ 18 := by ring
  have hPmem : P ∈ leaves C L := by
    simp only [leaves, mem_image, mem_filter, mem_powerset]
    exact ⟨I, ⟨hIC, hsid⟩, rfl⟩
  obtain ⟨hsub, hdeg, hQ, hPc⟩ := terminal_census hC hCcard hL12 hscale P hPmem
  obtain ⟨-, -, hfol, -, -, -⟩ := refinement_path C I L h3 hIC hsid
  replace hfol : P.follows I := hfol
  -- The record has at most `72 x^14` points.
  have hF : (P.fixed.card : ℝ) ≤ 72 * x ^ 14 := by
    have hu : (12 : ℝ) ≤ x ^ 4 := le_trans (by norm_num) hx4
    have hr : 0 < 12 / x ^ 4 := by positivity
    have h18 : 18 ≤ (12 / x ^ 4) * Erdos530Gap94.level (x ^ 4) := by
      have hceil : 3 * x ^ 4 / 2 ≤ (Erdos530Gap94.level (x ^ 4) : ℝ) := Nat.le_ceil _
      calc (18 : ℝ) = (12 / x ^ 4) * (3 * x ^ 4 / 2) := by field_simp; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hceil hr.le
    have hfix := Erdos530Gap103.fixed_card_le_of_level h3 h18 hIC hsid
    change (P.fixed.card : ℝ) ≤ _ at hfix
    calc (P.fixed.card : ℝ) ≤ (12 / x ^ 4) * C.card := hfix
      _ ≤ (12 / x ^ 4) * (6 * x ^ 18) := by gcongr
      _ = 72 * x ^ 14 := by field_simp; ring
  clear_value P
  clear_value L x
  have hx14 : (0 : ℝ) ≤ x ^ 14 := by positivity
  have hx16 : (0 : ℝ) ≤ x ^ 16 := by positivity
  have e16 : x ^ 16 = x ^ 2 * x ^ 14 := by ring
  -- The live part of the target.
  set Y := I ∩ P.live with hY
  have hYind : P.graph.IsIndepSet (Y : Set ℕ) := hfol.2
  have hIY : (I.card : ℝ) ≤ P.fixed.card + Y.card := by
    have hsubIY : I ⊆ P.fixed ∪ Y := by
      intro a ha
      rcases mem_union.mp (hfol.1 ha) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, h⟩)
    exact_mod_cast (card_le_card hsubIY).trans (card_union_le _ _)
  have hIlo : κ * x ^ 16 ≤ I.card := by
    have h1 : (1 - (1 - κ)) * Real.sqrt M ≤ (seedSize M (1 - κ) : ℝ) := Nat.le_ceil _
    have e : (1 - (1 - κ)) * Real.sqrt M = κ * x ^ 16 := by
      rw [hwm']; ring
    rw [e] at h1
    exact h1.trans (by exact_mod_cast hI)
  have h72' : 72 * x ^ 14 ≤ (κ - σ) * x ^ 16 := by
    have := mul_le_mul_of_nonneg_right h72 hx14
    linarith [show (κ - σ) * x ^ 2 * x ^ 14 = (κ - σ) * x ^ 16 by ring]
  have hYlo : σ * x ^ 16 ≤ Y.card := by linarith
  have hσx : (0 : ℝ) ≤ σ * x ^ 16 := mul_nonneg hσ.le hx16
  obtain ⟨S, hSY, hScard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hYlo)
  have hSlo : σ * x ^ 16 ≤ (S.card : ℝ) := by rw [hScard]; exact Nat.le_ceil _
  have hShi : (S.card : ℝ) < σ * x ^ 16 + 1 := by
    rw [hScard]; exact Nat.ceil_lt_add_one hσx
  have hSU : S ⊆ P.live := hSY.trans inter_subset_right
  -- The outsider density `β = A − σ − 1` is positive.
  set β := A - σ - 1 with hβdef
  have hβ : 0 < β := pos_of_mul_pos_right (by linarith) hσ.le
  have hβx : (0 : ℝ) ≤ β * x ^ 16 := mul_nonneg hβ.le hx16
  have h73 : 72 * x ^ 14 + 1 ≤ x ^ 16 := by
    have h1 : (1 : ℝ) ≤ x ^ 14 := one_le_pow₀ hx1
    have := mul_le_mul_of_nonneg_right hx2 hx14
    nlinarith
  -- Suppose the leaf output has at least `A m` points.
  by_contra hbig
  replace hbig := not_lt.mp hbig
  rw [hwm'] at hbig
  have hlive : A * x ^ 16 - 72 * x ^ 14 ≤ P.live.card := by
    have : ((P.fixed ∪ P.live).card : ℝ) ≤ P.fixed.card + P.live.card := by
      exact_mod_cast card_union_le _ _
    linarith
  have hout : β * x ^ 16 ≤ (P.live \ S).card := by
    have : (P.live.card : ℝ) ≤ (P.live \ S).card + S.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    have e : β * x ^ 16 = A * x ^ 16 - σ * x ^ 16 - x ^ 16 := by rw [hβdef]; ring
    linarith
  obtain ⟨B, hBU, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hout)
  have hBlo : β * x ^ 16 ≤ (B.card : ℝ) := by rw [hBcard]; exact Nat.le_ceil _
  have hBhi : (B.card : ℝ) ≤ (A - σ) * x ^ 16 := by
    have : (B.card : ℝ) < β * x ^ 16 + 1 := by
      rw [hBcard]; exact Nat.ceil_lt_add_one hβx
    have h1 : (1 : ℝ) ≤ x ^ 16 := one_le_pow₀ hx1
    have e : (A - σ) * x ^ 16 = β * x ^ 16 + x ^ 16 := by rw [hβdef]; ring
    linarith
  -- Distance packing with `J = 2` and `H = x^10`.
  have hH : (1 : ℝ) ≤ x ^ 10 := one_le_pow₀ hx1
  have hsep : 2 * (B.card : ℝ) * 2 ≤ (x ^ 10) ^ 2 := by
    have e : (x ^ 10) ^ 2 = x ^ 4 * x ^ 16 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h4 hx16
    linarith
  have hSind : P.graph.IsIndepSet (S : Set ℕ) := Set.Pairwise.mono (coe_subset.mpr hSY) hYind
  have hSsid : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hsid (coe_subset.mpr (hSY.trans inter_subset_left))
  obtain ⟨Am, g, hmat, hloss⟩ :=
    mapped_packing hSU hSind hBU (repBound_two_of_sidon hSsid) hdeg hH hsep
  have hLC : P.live ⊆ host M := subset_union_right.trans (hsub.trans hC)
  have hAcard := card_matched_le (hSU.trans hLC) ((hBU.trans sdiff_subset).trans hLC)
    (disjoint_of_subset_left hBU sdiff_disjoint) hmat
  have hA2 : (Am.card : ℝ) ≤ 2 * x ^ 32 := by
    rw [← hMx]
    exact_mod_cast hAcard.trans (by omega)
  have hsplit : ((B.card : ℝ) * S.card) = ((B ×ˢ S) \ Am).card + Am.card := by
    have := card_sdiff_add_card_eq_card hmat.1
    rw [card_product] at this
    exact_mod_cast this.symm
  -- The loss is at most `lossConst σ A · x^30`.
  set Pc := (progCount P.live : ℝ) with hPcdef
  set Qc := ((edgeFreeQuadruples P.graph P.live).card : ℝ) with hQcdef
  have hPc0 : 0 ≤ Pc := Nat.cast_nonneg _
  have hPcle : Pc ≤ 160 * x ^ 29 := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h1 : Pc ^ 2 ≤ 39 * (6 * x ^ 18) ^ 3 * (2 * x ^ 4) := by
      calc Pc ^ 2 ≤ 39 * (6 * x ^ 18) ^ 3 * L := hPc
        _ ≤ _ := by gcongr
    have h2 : 39 * (6 * x ^ 18) ^ 3 * (2 * x ^ 4) ≤ (160 * x ^ 29) ^ 2 := by
      have : (0 : ℝ) ≤ x ^ 58 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ hPc0 (by positivity) (by norm_num)).mp (h1.trans h2)
  have hQcle : Qc ≤ 48 * x ^ 30 := by
    calc Qc ≤ 6 * x ^ 18 * (L : ℝ) ^ 3 := hQ
      _ ≤ 6 * x ^ 18 * (2 * x ^ 4) ^ 3 := by gcongr
      _ = 48 * x ^ 30 := by ring
  have hS1 : (S.card : ℝ) ≤ (σ + 1) * x ^ 16 := by
    have h1 : (1 : ℝ) ≤ x ^ 16 := one_le_pow₀ hx1
    linarith [show (σ + 1) * x ^ 16 = σ * x ^ 16 + x ^ 16 by ring]
  have hAσ : 0 ≤ A - σ := by linarith
  have hlossle : loss B S L 2 (x ^ 10) Pc Qc ≤ lossConst σ A * x ^ 30 := by
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hx28 : x ^ 28 ≤ x ^ 30 := pow_le_pow_right₀ hx1 (by norm_num)
    have hx29 : x ^ 29 ≤ x ^ 30 := pow_le_pow_right₀ hx1 (by norm_num)
    have ht1 : 8 * (B.card : ℝ) ^ 2 * 2 * S.card / (x ^ 10) ^ 2 ≤
        16 * (A - σ) ^ 2 * (σ + 1) * x ^ 30 := by
      rw [div_le_iff₀ (by positivity)]
      have hB2 : (B.card : ℝ) ^ 2 ≤ ((A - σ) * x ^ 16) ^ 2 := pow_le_pow_left₀ hB0 hBhi 2
      have := mul_le_mul hB2 hS1 hS0 (by positivity)
      have hc : 0 ≤ (A - σ) ^ 2 * (σ + 1) := by
        have : 0 ≤ σ + 1 := by linarith
        positivity
      have h3 : (A - σ) ^ 2 * (σ + 1) * x ^ 28 * (x ^ 10) ^ 2 ≤
          (A - σ) ^ 2 * (σ + 1) * x ^ 30 * (x ^ 10) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx28 hc) (by positivity)
      have e1 : ((A - σ) * x ^ 16) ^ 2 * ((σ + 1) * x ^ 16) =
          (A - σ) ^ 2 * (σ + 1) * x ^ 28 * (x ^ 10) ^ 2 := by ring
      linarith
    have ht2 : (B.card : ℝ) * L * (1 + 300 * 2 + 8 * x ^ 10) ≤ 1218 * (A - σ) * x ^ 30 := by
      have h1 := mul_le_mul hBhi hLhi hL0 (by positivity)
      have h609 : 1 + 300 * 2 + 8 * x ^ 10 ≤ 609 * x ^ 10 := by linarith
      have h2 := mul_le_mul h1 h609 (by positivity) (by positivity)
      have e : (A - σ) * x ^ 16 * (2 * x ^ 4) * (609 * x ^ 10) = 1218 * (A - σ) * x ^ 30 := by
        ring
      linarith
    have h48 : 48 * Pc ≤ 7680 * x ^ 30 := by linarith
    have h100 : 100 * Qc ≤ 4800 * x ^ 30 := by linarith
    have e : lossConst σ A * x ^ 30 = 16 * (A - σ) ^ 2 * (σ + 1) * x ^ 30 +
        1218 * (A - σ) * x ^ 30 + 12480 * x ^ 30 := by unfold lossConst; ring
    unfold loss
    linarith
  have hx30 : (0 : ℝ) < x ^ 30 := by positivity
  have hK' : lossConst σ A * x ^ 30 < (β * σ - 2) * x ^ 32 := by
    have := mul_lt_mul_of_pos_right hK hx30
    have e : (σ * β - 2) * x ^ 2 * x ^ 30 = (β * σ - 2) * x ^ 32 := by ring
    linarith
  have hprod := mul_le_mul hBlo hSlo hσx (Nat.cast_nonneg _)
  have e : β * x ^ 16 * (σ * x ^ 16) = β * σ * x ^ 32 := by ring
  linarith

/-- The first seed size `⌈x^14⌉` is at most the target `⌈κ m⌉` once `κ x² ≥ 1`. -/
theorem first_size_le {M : ℕ} (hm : Erdos530Gap94.LargeHost M) {κ : ℝ}
    (hκ : 1 ≤ κ * w M ^ 2) : firstSize M ≤ seedSize M (1 - κ) := by
  obtain ⟨hw, hw16⟩ := scale_facts hm
  apply Nat.ceil_mono
  have h : Real.sqrt (M : ℝ) = w M ^ 16 := hw16.symm
  rw [h]
  have h0 : (0 : ℝ) ≤ w M ^ 14 := by
    have : (0 : ℝ) ≤ w M := le_trans (by norm_num) hw
    positivity
  have := mul_le_mul_of_nonneg_right hκ h0
  linarith [show κ * w M ^ 2 * w M ^ 14 = (1 - (1 - κ)) * w M ^ 16 by ring]

/-- `w M = M^(1/32)` tends to infinity. -/
theorem tendsto_w : Tendsto (fun M : ℕ => w M) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **S2.** The outer cover at target density `κ`, seed density `σ ∈ (0, κ)` and cap `A`
with `σ (A − σ − 1) > 2`: eventually in `M`, containers of at most `A √M` sites cover every
Sidon set of size `⌈κ √M⌉` in `[1, M]`, with log count Gap94's `outerCost M`. -/
theorem outer_cover_eventually {κ σ A : ℝ} (hσ : 0 < σ) (hσκ : σ < κ)
    (hA : 2 < σ * (A - σ - 1)) :
    ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * Real.sqrt M) (outerCost M) := by
  set T : ℝ := max (max 1 (72 / (κ - σ)))
    (max (4 * (A - σ)) ((lossConst σ A + 1) / (σ * (A - σ - 1) - 2))) with hT
  have hm : ∀ᶠ M : ℕ in atTop, (2 : ℝ) ^ 512 ≤ Real.sqrt M :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [tendsto_w.eventually_ge_atTop T, hm] with M hwT hmM
  have hm94 : Erdos530Gap94.LargeHost M :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hmM
  set x := w M with hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwT
  have hxx2 : x ≤ x ^ 2 := by nlinarith
  have hxx4 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hκσ : 0 < κ - σ := by linarith
  have hd : 0 < σ * (A - σ - 1) - 2 := by linarith
  have h72 : 72 ≤ (κ - σ) * x ^ 2 := by
    have h1 : 72 / (κ - σ) ≤ x ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hwT.trans hxx2)
    rw [div_le_iff₀ hκσ] at h1
    linarith
  have h4 : 4 * (A - σ) ≤ x ^ 4 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hwT.trans hxx4)
  have hK : lossConst σ A < (σ * (A - σ - 1) - 2) * x ^ 2 := by
    have h1 : (lossConst σ A + 1) / (σ * (A - σ - 1) - 2) ≤ x ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hwT.trans hxx2)
    rw [div_le_iff₀ hd] at h1
    linarith
  have hκ1 : 1 ≤ κ * x ^ 2 := by
    have : 0 ≤ σ * x ^ 2 := mul_nonneg hσ.le (by positivity)
    nlinarith
  obtain ⟨F, hFcard, hFsub, hFcov⟩ := first_cover_ge hm94 (first_size_le hm94 hκ1)
  set X := (72 * Erdos530Gap94.m M / w M ^ 2) * (1 + Real.log (Erdos530Gap94.m M) / 4)
    with hX
  let out : Finset ℕ → Finset (Finset ℕ) := fun C =>
    (leaves C (firstLevel M)).image fun P => P.fixed ∪ P.live
  let family := (F.biUnion out).filter fun D => D ⊆ host M ∧ (D.card : ℝ) ≤ A * Real.sqrt M
  refine ⟨family, ?_, fun D hD => (mem_filter.mp hD).2, ?_⟩
  · have hleaf : ∀ C ∈ F, ((out C).card : ℝ) ≤ Real.exp X := fun C hC =>
      (Nat.cast_le.mpr card_image_le).trans (first_leaf_count hm94 (hFsub C hC).2).2
    calc (family.card : ℝ) ≤ (F.biUnion out).card := by exact_mod_cast card_filter_le _ _
      _ ≤ ∑ C ∈ F, ((out C).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _C ∈ F, Real.exp X := sum_le_sum hleaf
      _ = F.card * Real.exp X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (firstCost M) * Real.exp X :=
        mul_le_mul_of_nonneg_right hFcard (Real.exp_pos _).le
      _ = Real.exp (outerCost M) := by rw [← Real.exp_add]; rfl
  · intro I hI hs hk
    obtain ⟨C, hC, hIC⟩ := hFcov I hI hs hk
    obtain ⟨hCh, hCcap⟩ := hFsub C hC
    obtain ⟨_, _, hfol, hin, _, _⟩ :=
      refinement_path C I (firstLevel M) (first_leaf_count hm94 hCcap).1 hIC hs
    have hlt := outer_leaf_size hσ hA hmM h72 h4 hK hCh hCcap hIC hs hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨C, hC, mem_image.mpr
      ⟨_, mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩, rfl⟩⟩,
      hin.trans hCh, hlt.le⟩, hfol.1⟩

/-- The body's margin `σ (A − 2) > 2` for a seed density `σ ≤ 1`. -/
theorem outer_cover_eventually' {κ σ A : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσκ : σ < κ)
    (hA : 2 < σ * (A - 2)) :
    ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * Real.sqrt M) (outerCost M) :=
  outer_cover_eventually hσ hσκ (by nlinarith)

/-- `0 ≤ outerCost M ≤ 1262 · w M^15` for every host with `m ≥ 2^224`. -/
theorem outerCost_le {M : ℕ} (hm : Erdos530Gap94.LargeHost M) :
    0 ≤ outerCost M ∧ outerCost M ≤ 1262 * w M ^ 15 := by
  have hle : outerCost M ≤ _ := outer_cost_le hm
  obtain ⟨hw, hM, -, -⟩ := first_scale hm
  obtain ⟨-, hw16⟩ := scale_facts hm
  have hw1 : 1 ≤ w M := le_trans (by norm_num) hw
  have hw0 : 0 < w M := by linarith
  have hlm : 0 ≤ Real.log (Erdos530Gap94.m M) := by
    rw [← hw16]; exact Real.log_nonneg (one_le_pow₀ hw1)
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by rw [hM]; exact one_le_pow₀ hw1)
  have h78 : Real.sqrt (M : ℝ) ^ (7 / 8 : ℝ) = w M ^ 14 := by
    rw [Erdos530Gap94.w, ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    norm_num
  have hlogm : Real.log (Real.sqrt M) = 16 * Real.log (w M) := by
    rw [show Real.sqrt (M : ℝ) = w M ^ 16 from hw16.symm, Real.log_pow]
    push_cast
    ring
  constructor
  · have t1 : 0 ≤ 2 * w M ^ 14 * (1 + 9 / 8 * Real.log (Erdos530Gap94.m M)) :=
      mul_nonneg (by positivity) (by linarith)
    have t2 : 0 ≤ (2 + 4 * w M ^ 4 * Real.log M) * Real.log M := by
      have := mul_nonneg (show (0 : ℝ) ≤ 4 * w M ^ 4 by positivity) hlM
      exact mul_nonneg (by linarith) hlM
    have t3 : 0 ≤ (72 * Erdos530Gap94.m M / w M ^ 2) * (1 + Real.log (Erdos530Gap94.m M) / 4) :=
      mul_nonneg (by positivity) (by linarith)
    unfold outerCost firstCost
    linarith
  · rw [h78, hlogm] at hle
    set x := w M with hx
    set l := Real.log x with hl
    have hl0 : 0 ≤ l := Real.log_nonneg hw1
    have hlx : l ≤ x := by linarith [Real.log_le_sub_one_of_pos hw0]
    have h1 : x ^ 14 * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * (16 * l)) ≤
        x ^ 14 * (1262 * x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    calc outerCost M ≤ _ := hle
      _ ≤ _ := h1
      _ = 1262 * x ^ 15 := by ring

/-- The log count of the cover is `o(√M)`. -/
theorem outerCost_div_sqrt_tendsto :
    Tendsto (fun M : ℕ => outerCost M / Real.sqrt M) atTop (𝓝 0) := by
  have hlim : Tendsto (fun M : ℕ => 1262 / w M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_w
  have hm : ∀ᶠ M : ℕ in atTop, Erdos530Gap94.LargeHost M :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hm] with M hM
    exact div_nonneg (outerCost_le hM).1 (Real.sqrt_nonneg _)
  · filter_upwards [hm] with M hM
    obtain ⟨hw, hw16⟩ := scale_facts hM
    have hw0 : 0 < w M := lt_of_lt_of_le (by norm_num) hw
    have h : Real.sqrt (M : ℝ) = w M ^ 16 := hw16.symm
    rw [h, div_le_div_iff₀ (by positivity) hw0]
    have := (outerCost_le hM).2
    have := mul_le_mul_of_nonneg_right this hw0.le
    linarith [show 1262 * w M ^ 15 * w M = 1262 * w M ^ 16 by ring]

end

end ErdosSwarm.Erdos530Marginal.OuterCoverK
