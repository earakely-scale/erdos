import ErdosSwarm.Erdos530Marginal.Main82
import ErdosSwarm.Erdos530Marginal.LargeEventK
import ErdosSwarm.Erdos530Marginal.LeafCount

/-!
# `ℓ(N) < (817/1000)√N` from `2^1024` (Erdős #530, Main82's row at `κ' = 10212/10⁵`)

`Main82` proves `ℓ(N) < (41/50)√N` at retention `q = 1/64` with target density
`κ = 1024/10⁴`. This module redoes that row at `κ' = 10212/10⁵`, so `8κ' = 0.81696 ≤ 0.817`,
with the same retention `1/64`, cap `24`, window error `ε = 10⁻⁸` and outer cost.

* K2 at `κ'` (`outer_leaf_size_24_817`): `Main82`'s K2 (`outer_leaf_size_24`) with the target
  size `⌈κ' m⌉`. The record still has at most `m/1000` points and `κ' − 1/1000 > 1/10`, so the
  live target keeps `m/10` points; the rest of the proof is unchanged.
* K at `κ'` (`outer_cover_817`): the cover of `outer_cover_of_host` for targets of size
  `⌈κ' m⌉`, with the same cap `24 m` and log count (`outer_cost_le`).
* The leaf count at rate `2g²/24` with `g = 5/10⁵` (`leaf_count_cost_817`): `LeafCount`'s
  `leaf_count_cost` with the tail rate `1/(48·10⁸)`. The log costs are below
  `48907/2^64 · m < 2.7·10⁻¹⁵ m`, far under `2.08·10⁻¹⁰ m`.
* The large event (`large_event_817`): `LargeEventK.large_event_at` at `p = 63/64`, cap `24`,
  `ε = 10⁻⁸`, gap `g = 5/10⁵`, record rate `r = 288/m^{1/8} ≤ 288/2^64` (`terminal_budget`).
  The slack: `(1 + ε)√d(1/64) ≤ 102065/10⁶` (as `d(1/64) < (102064/10⁶)²`),
  `√(d(1 + ε)) ≤ 1 ≤ 4·10⁻⁶ m`, and `102065/10⁶ + 5/10⁵ + 10⁻⁶ + 4·10⁻⁶ = κ'`.
* The host (`host_bounds_817`, `host_of_events_817`): as in `Main82`, with `8κ' ≤ 817/1000`.

Exports: `visible_gap_817 : ∀ N ≥ 2^1024, ℓ(N) < (817/1000)√N` and
`limsup_le_817 : limsup ℓ(N)/√N ≤ 817/1000`.
-/

namespace ErdosSwarm.Erdos530Marginal.Main817

open Filter Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves)
open ErdosSwarm.Erdos530Gap96 (progCount)
open ErdosSwarm.Erdos530Gap94 (Cover w firstSize firstCost firstLevel scale_facts
  terminal_census mapped_packing card_matched_le repBound_two_of_sidon loss first_leaf_count)
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical

noncomputable section

/- ## K at `κ' = 10212/10⁵` -/

/-- The target `⌈κ' m⌉` is at least the seed size `⌈w^14⌉`. -/
theorem first_size_le_target_817 {M : ℕ} (hm : Erdos530Gap94.LargeHost M) :
    firstSize M ≤ seedSize M (1 - 10212 / 100000) := by
  obtain ⟨hw, hw16⟩ := scale_facts hm
  apply Nat.ceil_mono
  have h : Real.sqrt (M : ℝ) = w M ^ 16 := hw16.symm
  rw [h]
  have hw2 : (25000 / 2553 : ℝ) ≤ w M ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 2)
  have h14 : w M ^ 14 * (25000 / 2553) ≤ w M ^ 14 * w M ^ 2 :=
    mul_le_mul_of_nonneg_left hw2 (by positivity)
  have e : w M ^ 14 * w M ^ 2 = w M ^ 16 := by ring
  nlinarith only [h14, e]

set_option maxHeartbeats 800000 in
/-- K2 at `κ'`. At the first level, the leaf output of a Sidon target of size at least
`⌈κ' m⌉` in a first container has fewer than `24 m` points. The proof of
`outer_leaf_size_24`; only the lower bound on `|I|` changes. -/
theorem outer_leaf_size_24_817 {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {C I : Finset ℕ}
    (hC : C ⊆ host M) (hCcard : (C.card : ℝ) ≤ 6 * w M ^ 18) (hIC : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) (hI : seedSize M (1 - 10212 / 100000) ≤ I.card) :
    let P := (follow C (firstLevel M) I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < 24 * Real.sqrt M := by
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
  -- The record has at most `72 x^14 ≤ m / 1000` points.
  have hF : (P.fixed.card : ℝ) ≤ x ^ 16 / 1000 := by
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
      _ ≤ x ^ 16 / 1000 := by
        nlinarith [mul_le_mul_of_nonneg_left hx2 (show (0 : ℝ) ≤ x ^ 14 by positivity),
          show (0 : ℝ) ≤ x ^ 14 by positivity]
  clear_value P
  clear_value L x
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
  have hIlo : (2553 / 25000 : ℝ) * x ^ 16 ≤ I.card := by
    have h1 : (1 - (1 - 10212 / 100000 : ℝ)) * Real.sqrt M ≤
        (seedSize M (1 - 10212 / 100000) : ℝ) := Nat.le_ceil _
    have e : (1 - (1 - 10212 / 100000 : ℝ)) * Real.sqrt M = 2553 / 25000 * x ^ 16 := by
      rw [hwm']; norm_num
    rw [e] at h1
    exact h1.trans (by exact_mod_cast hI)
  have hx16 : (2 : ℝ) ^ 8 ≤ x ^ 16 := by
    calc (2 : ℝ) ^ 8 ≤ 2 ^ 32 := by norm_num
      _ ≤ x := hw
      _ ≤ x ^ 16 := le_self_pow₀ hx1 (by norm_num)
  have hx16' : (0 : ℝ) ≤ x ^ 16 := by positivity
  have hYlo : x ^ 16 / 10 ≤ Y.card := by linarith
  obtain ⟨S, hSY, hScard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hYlo)
  have hSlo : x ^ 16 / 10 ≤ (S.card : ℝ) := by rw [hScard]; exact Nat.le_ceil _
  have hShi : (S.card : ℝ) < x ^ 16 / 10 + 1 := by
    rw [hScard]; exact Nat.ceil_lt_add_one (by positivity)
  have hSU : S ⊆ P.live := hSY.trans inter_subset_right
  -- Suppose the leaf output has at least `24 m` points.
  by_contra hbig
  replace hbig := not_lt.mp hbig
  rw [hwm'] at hbig
  have hlive : 24 * x ^ 16 - x ^ 16 / 1000 ≤ P.live.card := by
    have : ((P.fixed ∪ P.live).card : ℝ) ≤ P.fixed.card + P.live.card := by
      exact_mod_cast card_union_le _ _
    linarith
  have hout : 22 * x ^ 16 ≤ (P.live \ S).card := by
    have : (P.live.card : ℝ) ≤ (P.live \ S).card + S.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith
  obtain ⟨B, hBU, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hout)
  have hBlo : 22 * x ^ 16 ≤ (B.card : ℝ) := by rw [hBcard]; exact Nat.le_ceil _
  have hBhi : (B.card : ℝ) ≤ 23 * x ^ 16 := by
    have : (B.card : ℝ) < 22 * x ^ 16 + 1 := by
      rw [hBcard]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Distance packing with `J = 2` and `H = x^10`.
  have hH : (1 : ℝ) ≤ x ^ 10 := one_le_pow₀ hx1
  have hsep : 2 * (B.card : ℝ) * 2 ≤ (x ^ 10) ^ 2 := by
    have : (x ^ 10) ^ 2 = x ^ 16 * x ^ 4 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hx4 (show (0 : ℝ) ≤ x ^ 16 by positivity)]
  have hSind : P.graph.IsIndepSet (S : Set ℕ) := Set.Pairwise.mono (coe_subset.mpr hSY) hYind
  have hSsid : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hsid (coe_subset.mpr (hSY.trans inter_subset_left))
  obtain ⟨A, g, hmat, hloss⟩ :=
    mapped_packing hSU hSind hBU (repBound_two_of_sidon hSsid) hdeg hH hsep
  have hLC : P.live ⊆ host M := subset_union_right.trans (hsub.trans hC)
  have hAcard := card_matched_le (hSU.trans hLC) ((hBU.trans sdiff_subset).trans hLC)
    (disjoint_of_subset_left hBU sdiff_disjoint) hmat
  have hA2 : (A.card : ℝ) ≤ 2 * x ^ 32 := by
    rw [← hMx]
    exact_mod_cast hAcard.trans (by omega)
  have hsplit : ((B.card : ℝ) * S.card) = ((B ×ˢ S) \ A).card + A.card := by
    have := card_sdiff_add_card_eq_card hmat.1
    rw [card_product] at this
    exact_mod_cast this.symm
  -- The loss (3) is below `M / 5`.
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
  have hS1 : (S.card : ℝ) ≤ x ^ 16 := by linarith
  have hlossle : loss B S L 2 (x ^ 10) Pc Qc < x ^ 32 / 5 := by
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have ht1 : 8 * (B.card : ℝ) ^ 2 * 2 * S.card / (x ^ 10) ^ 2 ≤ 8464 * x ^ 28 := by
      rw [div_le_iff₀ (by positivity)]
      have hB2 : (B.card : ℝ) ^ 2 ≤ (23 * x ^ 16) ^ 2 := pow_le_pow_left₀ hB0 hBhi 2
      have := mul_le_mul hB2 hS1 hS0 (by positivity)
      linarith
    have ht2 : (B.card : ℝ) * L * (1 + 300 * 2 + 8 * x ^ 10) ≤
        27646 * x ^ 20 + 368 * x ^ 30 := by
      have h1 := mul_le_mul hBhi hLhi hL0 (by positivity)
      have h2 :=
        mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + 300 * 2 + 8 * x ^ 10 by positivity)
      linarith
    have hx2' : (18446744073709551616 : ℝ) ≤ x ^ 2 := by norm_num at hx2; exact hx2
    have hx10 : (4294967296 : ℝ) ≤ x ^ 10 := by
      have := le_trans hw (le_self_pow₀ hx1 (show 10 ≠ 0 by norm_num)); norm_num at this
      exact this
    have hw' : (4294967296 : ℝ) ≤ x := by norm_num at hw; exact hw
    have e28 : 8464 * x ^ 28 ≤ x ^ 30 := by
      have := mul_le_mul_of_nonneg_left hx2' (show (0 : ℝ) ≤ x ^ 28 by positivity)
      have h0 : (0 : ℝ) ≤ x ^ 28 := by positivity
      linarith
    have e20 : 27646 * x ^ 20 ≤ x ^ 30 := by
      have := mul_le_mul_of_nonneg_left hx10 (show (0 : ℝ) ≤ x ^ 20 by positivity)
      have h0 : (0 : ℝ) ≤ x ^ 20 := by positivity
      linarith
    have e29 : 7680 * x ^ 29 ≤ x ^ 30 := by
      have := mul_le_mul_of_nonneg_left hw' (show (0 : ℝ) ≤ x ^ 29 by positivity)
      have h0 : (0 : ℝ) ≤ x ^ 29 := by positivity
      linarith
    have e32 : 5 * 5171 * x ^ 30 < x ^ 32 := by
      have h0 : (0 : ℝ) < x ^ 30 := by positivity
      have := mul_le_mul_of_nonneg_left hx2' h0.le
      linarith
    unfold loss
    linarith
  have hprod := mul_le_mul hBlo hSlo (by positivity) (Nat.cast_nonneg _)
  have h32 : 22 * x ^ 16 * (x ^ 16 / 10) = 11 / 5 * x ^ 32 := by ring
  linarith

/-- **K at `κ'`.** The outer cover at seed density `1/10`: containers of at most `24 m` sites
for every Sidon target of size `⌈κ' m⌉`, `κ' = 10212/10⁵`, with `outer_cover_of_host`'s log
count, for every host with `m ≥ 2^512`. -/
theorem outer_cover_817 {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    Cover M (seedSize M (1 - 10212 / 100000)) (24 * Real.sqrt M)
      (Real.sqrt M ^ (7 / 8 : ℝ) *
        (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * Real.log (Real.sqrt M))) := by
  have hm94 : Erdos530Gap94.LargeHost M :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hm
  obtain ⟨F, hFcard, hFsub, hFcov⟩ := first_cover_ge hm94 (first_size_le_target_817 hm94)
  set X := (72 * Erdos530Gap94.m M / w M ^ 2) * (1 + Real.log (Erdos530Gap94.m M) / 4)
    with hX
  let out : Finset ℕ → Finset (Finset ℕ) := fun C =>
    (leaves C (firstLevel M)).image fun P => P.fixed ∪ P.live
  let family := (F.biUnion out).filter fun D => D ⊆ host M ∧ (D.card : ℝ) ≤ 24 * Real.sqrt M
  refine ⟨family, ?_, fun D hD => (mem_filter.mp hD).2, ?_⟩
  · have hleaf : ∀ C ∈ F, ((out C).card : ℝ) ≤ Real.exp X := fun C hC =>
      (Nat.cast_le.mpr card_image_le).trans (first_leaf_count hm94 (hFsub C hC).2).2
    calc (family.card : ℝ) ≤ (F.biUnion out).card := by exact_mod_cast card_filter_le _ _
      _ ≤ ∑ C ∈ F, ((out C).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _C ∈ F, Real.exp X := sum_le_sum hleaf
      _ = F.card * Real.exp X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (firstCost M) * Real.exp X :=
        mul_le_mul_of_nonneg_right hFcard (Real.exp_pos _).le
      _ = Real.exp (firstCost M + X) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (outer_cost_le hm94)
  · intro I hI hs hk
    obtain ⟨C, hC, hIC⟩ := hFcov I hI hs hk
    obtain ⟨hCh, hCcap⟩ := hFsub C hC
    obtain ⟨_, _, hfol, hin, _, _⟩ :=
      refinement_path C I (firstLevel M) (first_leaf_count hm94 hCcap).1 hIC hs
    have hlt := outer_leaf_size_24_817 hm hCh hCcap hIC hs hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨C, hC, mem_image.mpr
      ⟨_, mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩, rfl⟩⟩,
      hin.trans hCh, hlt.le⟩, hfol.1⟩

/- ## The leaf count at rate `2g²/24`, `g = 5/10⁵` -/

/-- `LeafCount.leaf_cost_arith` at the rate `2 (5/10⁵)²/24 = 1/(48·10⁸)`. -/
theorem leaf_cost_arith_817 {x ℓ : ℝ} (hx : (2 : ℝ) ^ 64 ≤ x) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ x / 2 ^ 64 + 63) :
    x ^ 7 * (650 + 738 * ℓ) + (1 + 16 * ℓ) < 1 / 4800000000 * x ^ 8 := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx7 : (1 : ℝ) ≤ x ^ 7 := one_le_pow₀ hx1
  have h1 : 1 + 16 * ℓ ≤ x ^ 7 * (1 + 16 * ℓ) := le_mul_of_one_le_left (by positivity) hx7
  have h2 : 651 + 754 * ℓ < 1 / 4800000000 * x := by
    have h3 : (48153 : ℝ) ≤ 48153 * x / 2 ^ 64 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h4 : x ^ 7 * (651 + 754 * ℓ) < x ^ 7 * (1 / 4800000000 * x) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  nlinarith

/-- `LeafCount.leaf_count_cost` at the tail rate `2g²/24` with `g = 5/10⁵`: for `m = √M ≥ 2^512`
and a container `C` with `|C| ≤ 24 m` whose final leaves (at any level `L`) have records of
at most `12 · 24 / m^(1/8) · m` sites, the outer cost, the leaf count and the tail multiply
to less than `1/(M + 1)`. -/
theorem leaf_count_cost_817 {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ 24 * Real.sqrt M) {L : ℕ}
    (hrec : ∀ P ∈ leavesT C (Thresholds.final L),
      (P.fixed.card : ℝ) ≤ 12 * 24 / Real.sqrt M ^ (1 / 8 : ℝ) * Real.sqrt M) :
    Real.exp (Real.sqrt M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
        Real.log (Real.sqrt M))) * ((leavesT C (Thresholds.final L)).card : ℝ) *
      Real.exp (-(2 * (5 / 100000) ^ 2 / 24 : ℝ) * Real.sqrt M) < 1 / ((M : ℝ) + 1) := by
  rw [show (2 * (5 / 100000) ^ 2 / 24 : ℝ) = 1 / 4800000000 by norm_num]
  set s := Real.sqrt M with hs
  set x := s ^ (1 / 8 : ℝ) with hxdef
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hm
  have hx0 : 0 < x := Real.rpow_pos_of_pos hs0 _
  have hsx : s = x ^ 8 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hs78 : s ^ (7 / 8 : ℝ) = x ^ 7 := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hx64 : (2 : ℝ) ^ 64 ≤ x := by
    by_contra h
    have h8 := pow_lt_pow_left₀ (not_le.mp h) hx0.le (by norm_num : (8 : ℕ) ≠ 0)
    rw [← hsx, ← pow_mul] at h8
    exact (not_le.mpr h8) hm
  have hlogs : Real.log s = 8 * Real.log x := by
    rw [hsx, Real.log_pow]
    norm_num
  set ℓ := Real.log x with hℓdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (le_trans (by norm_num) hx64)
  have hℓ : ℓ ≤ x / 2 ^ 64 + 63 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 64 by positivity)
    rw [Real.log_div hx0.ne' (by positivity), Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    push_cast at h1
    linarith
  -- The leaf count at `r = 12 / x`.
  have hr0 : (0 : ℝ) < 12 / x := by positivity
  have hr1 : 12 / x ≤ 1 := by
    rw [div_le_one hx0]
    exact le_trans (by norm_num) hx64
  have hF : 12 * 24 / x * s = 288 * x ^ 7 := by
    rw [hsx]
    field_simp
    ring
  have hcount := leaf_count_of_records (L := L) (F := 288 * x ^ 7) hr0 hr1 (by
      rw [← hF]
      calc (C.card : ℝ) * (12 / x) ≤ 24 * s * (12 / x) := mul_le_mul_of_nonneg_right hC hr0.le
        _ = 12 * 24 / x * s := by ring) (fun P hP => hF ▸ hrec P hP)
  have hlogr : Real.log (12 / x) = Real.log 12 - ℓ := Real.log_div (by norm_num) hx0.ne'
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hcount' : ((leavesT C (Thresholds.final L)).card : ℝ) ≤
      Real.exp (288 * x ^ 7 * (1 + ℓ)) := by
    refine hcount.trans (Real.exp_le_exp.mpr ?_)
    rw [hlogr]
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 288 * x ^ 7) hlog12
    linarith
  -- `log (M + 1) ≤ 1 + 16 log x`.
  have hM1 : Real.log ((M : ℝ) + 1) ≤ 1 + 16 * ℓ := by
    have hMs : (M : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
    have hx16 : (1 : ℝ) ≤ x ^ 16 := one_le_pow₀ (le_trans (by norm_num) hx64)
    have hle : (M : ℝ) + 1 ≤ 2 * x ^ 16 := by
      rw [hMs, hsx]
      nlinarith
    calc Real.log ((M : ℝ) + 1) ≤ Real.log (2 * x ^ 16) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + 16 * ℓ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ 1 + 16 * ℓ := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  have harith := leaf_cost_arith_817 hx64 hℓ0 hℓ
  rw [hs78, hlogs]
  calc _ ≤ Real.exp (x ^ 7 * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * (8 * ℓ))) *
          Real.exp (288 * x ^ 7 * (1 + ℓ)) * Real.exp (-(1 / 4800000000) * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount' (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (x ^ 7 * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * (8 * ℓ)) +
          288 * x ^ 7 * (1 + ℓ) + -(1 / 4800000000) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (-Real.log ((M : ℝ) + 1)) := by
        refine Real.exp_lt_exp.mpr ?_
        rw [hsx]
        linarith
    _ = 1 / ((M : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/- ## The large event -/

/-- `(1 + ε)√d(1/64) ≤ 102065/10⁶`, from `d(1/64) ≤ (102064/10⁶)²`. -/
theorem sqrt_dq_le : (1 + eps) * Real.sqrt (dq (1 - (delta : ℝ))) ≤ 102065 / 1000000 := by
  have hd : Real.sqrt (dq (1 - (delta : ℝ))) ≤ 102064 / 1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [dq, delta]⟩
  have he : (0 : ℝ) ≤ 1 + eps := by norm_num [eps]
  calc (1 + eps) * Real.sqrt (dq (1 - (delta : ℝ))) ≤ (1 + eps) * (102064 / 1000000) :=
        mul_le_mul_of_nonneg_left hd he
    _ ≤ 102065 / 1000000 := by norm_num [eps]

/-- `√(d(1/64)(1 + ε)) ≤ 1`. -/
theorem sqrt_dq_eps_le_one : Real.sqrt (dq (1 - (delta : ℝ)) * (1 + eps)) ≤ 1 :=
  Real.sqrt_le_one.mpr (by norm_num [dq, delta, eps])

/-- The slack of `large_event_at`: record, marginal bound and gap fit under `κ' m`. -/
theorem slack_817 {M : ℕ} (hm : LargeHost M) :
    12 * 24 / m M ^ (1 / 8 : ℝ) * m M + ((1 + eps) * Real.sqrt (dq (1 - (delta : ℝ))) * m M +
      Real.sqrt (dq (1 - (delta : ℝ)) * (1 + eps))) + 5 / 100000 * m M ≤
        10212 / 100000 * m M := by
  obtain ⟨hμ, -⟩ := TerminalBudgetProof.mu_facts hm
  have hμ0 : (0 : ℝ) < m M ^ (1 / 8 : ℝ) := lt_of_lt_of_le (by positivity) hμ
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have hr : 12 * 24 / m M ^ (1 / 8 : ℝ) ≤ 1 / 1000000 := by
    rw [div_le_iff₀ hμ0]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hμ (by norm_num))
  have hbig : (250000 : ℝ) ≤ m M :=
    le_trans (le_trans (by norm_num : (250000 : ℝ) ≤ 2 ^ 18)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 18 ≤ 512))) hm
  have h1 := mul_le_mul_of_nonneg_right hr hm0
  have h2 := mul_le_mul_of_nonneg_right sqrt_dq_le hm0
  have h3 := sqrt_dq_eps_le_one
  linarith only [h1, h2, h3, hbig]

/-- The probability that a target of size `⌈κ' m⌉` survives is below `1/(M+1)`. -/
theorem large_event_817 {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (survivors M ω) (seedSize M (1 - 10212 / 100000))} <
      1 / ((M : ℝ) + 1) := by
  have hM : 0 < M := Nat.cast_pos.mp (Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) hm))
  have hm' : (2 : ℝ) ^ 512 ≤ Real.sqrt M := hm
  exact LargeEventK.large_event_at hM delta (by norm_num [delta]) (by norm_num [delta])
    (A := 24) (ε := eps) (g := 5 / 100000) (by norm_num) (by norm_num [eps]) (by norm_num)
    (slack_817 hm) (outer_cover_817 hm')
    (fun C hC hcard P hP => terminal_budget hm hC hcard P hP)
    (fun C _ hcard => leaf_count_cost_817 hm' hcard fun P hP =>
      (terminal_budget hm ‹_› hcard P hP).choose_spec.choose_spec.2.2)

/- ## Host -/

/-- H2 at `κ'`: `M = 64 N` is a large host, `N ≤ M` and `κ' m ≤ (817/1000)√N`. -/
theorem host_bounds_817 (N : ℕ) (hN : 2 ^ 1024 ≤ N) :
    let M := hostM N
    LargeHost M ∧ N ≤ M ∧ 10212 / 100000 * m M ≤ (817 / 1000 : ℝ) * Real.sqrt N := by
  intro M
  have hM : (M : ℝ) = 64 * N := by simp [M, Main82.hostM_eq]
  have hN' : (2 : ℝ) ^ 1024 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le ?_, by simp [M, Main82.hostM_eq]; omega, ?_⟩
  · rw [← pow_mul, hM]
    have h64 : (N : ℝ) ≤ 64 * N := le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
    exact (le_of_eq (by norm_num)).trans (hN'.trans h64)
  · rw [m, hM, Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

/-- H3 at `κ'`. The strict comparison of the two events gives a host of exactly `N` points. -/
theorem host_of_events_817 (N : ℕ) (hN : 2 ^ 1024 ≤ N)
    (hbad : (deletionLaw (host (hostM N)) delta).real
      {ω | containsSidon (survivors (hostM N) ω) (seedSize (hostM N) (1 - 10212 / 100000))} <
        1 / ((hostM N : ℝ) + 1)) :
    ∃ B : Finset ℕ, B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (817 / 1000 : ℝ) * Real.sqrt N := by
  let M := hostM N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧
      ¬containsSidon (survivors M ω) (seedSize M (1 - 10212 / 100000)) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (seedSize M (1 - 10212 / 100000))} :=
      fun _ hω => h _ hω
    exact (not_le_of_gt hbad)
      ((exact_size_mass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, _, hk⟩ := host_bounds_817 N hN
  obtain ⟨B, -, hB, hs⟩ := Main82.trim_survivors' (A := survivors M ω) hcard.ge habs
    (by simpa using hk)
  exact ⟨B, hB, hs⟩

/- ## Exports -/

/-- **Erdős #530, the `817/1000` row.** For every `N ≥ 2^1024`, `ℓ(N) < (817/1000)√N`. -/
theorem visible_gap_817 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (817 / 1000) * Real.sqrt N := by
  intro N hN
  obtain ⟨B, hB, hs⟩ := host_of_events_817 N hN (large_event_817 (host_bounds_817 N hN).1)
  exact ell_lt_of_host hB hs

/-- The `817/1000` upper bound for the limsup of `ℓ(N)/√N`. -/
theorem limsup_le_817 :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 817 / 1000 :=
  Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap visible_gap_817

end

end ErdosSwarm.Erdos530Marginal.Main817
