import ErdosSwarm.Erdos530Gap94.Census
import ErdosSwarm.Erdos530Gap94.FirstCover
import ErdosSwarm.Erdos530Gap94.OuterLeafSize
import ErdosSwarm.Erdos530Gap94.PackedUpper

/-!
# K: the outer cover at seed density `1/10` (Erdős #530, marginal plan)

Brief K of `PLAN.md`, for `outer_cover` in `Plan.lean`. Write `m = √M`, `w = m^(1/16)` and
`k = 1024/10000`. The constants of `Plan.lean` (`target`, `outerCost`, `LargeHost`) are
written out literally here, so `outer_cover_of_host` unfolds to Plan's statement.

* K1 `first_cover_ge`: Gap94's first cover (`first_cover_of`, from the accepted
  `seed_facts` and `graph_records`) works for Sidon targets of every size
  `k ≥ firstSize M = ⌈w^14⌉`, with cap `6 w^18` and cost `firstCost M`. The target
  `⌈k m⌉` is at least `firstSize M` (`first_size_le_target`).
* K2 `outer_leaf_size_24`: refine a first container at `firstLevel M = ⌈3 w^4/2⌉`,
  following a Sidon target `I` of size at least `⌈k m⌉`. The record has at most
  `72 w^14 ≤ m/1000` points, so the live target has at least `m/10`. If the leaf output
  had `24 m` points, take `|S| = ⌈m/10⌉` live target points and `|B| = ⌈22 m⌉` outsiders.
  Distance packing (`mapped_packing`) with `J = 2` (the target is Sidon) and `H = w^10`,
  with the census `terminal_census`, keeps all but `D < M/5` incidences of `B × S`, and
  each kept distance in `[1, M − 1]` occurs at most twice. So
  `11 M / 5 ≤ |B||S| ≤ 2 (M − 1) + D < 11 M / 5`.
* K3 `outer_cover_of_host`: the union of the narrow leaf outputs over the first containers
  (as Gap94 `outer_cover_of_parts`). Its log count is
  `firstCost M + 72 w^14 (1 + log m / 4) ≤ m^(7/8) (362 + (225/4) log m)` (`outer_cost_le`).

Source: `experiments/erdos530/upper-push/NOTES.md` ("Explicit finite rows") and
`experiments/erdos530/upper-slope/NOTES.md` §1.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves)
open ErdosSwarm.Erdos530Gap96 (progCount)
open ErdosSwarm.Erdos530Gap94 (Cover w firstSize firstCost firstLevel scale_facts first_scale
  seed_choose_le small_subsets_card first_container_size seed_facts graph_records
  terminal_census mapped_packing card_matched_le repBound_two_of_sidon loss first_leaf_count)
open scoped Classical

noncomputable section

/-- K1. Gap94's first cover for Sidon targets of any size `k ≥ firstSize M`: the proof of
`first_cover_of` only uses `firstSize M ≤ |I|`. -/
theorem first_cover_ge {M k : ℕ} (hm : Erdos530Gap94.LargeHost M) (hk : firstSize M ≤ k) :
    Cover M k (6 * w M ^ 18) (firstCost M) := by
  have hs := seed_facts
  have hr := graph_records seed_facts hm
  obtain ⟨hw, hM, _, _⟩ := first_scale hm
  have hw1 : 1 ≤ w M := le_trans (by norm_num) hw
  set X : ℝ := 1 + 4 * w M ^ 4 * Real.log M with hXdef
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ M := by
      rw [hM]
      calc (2 : ℝ) ≤ 2 ^ 14 := by norm_num
        _ ≤ w M := hw
        _ = w M ^ 1 := (pow_one _).symm
        _ ≤ w M ^ 32 := pow_le_pow_right₀ hw1 (by norm_num)
    exact_mod_cast this
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hX0 : 0 ≤ X := by positivity
  -- The decoder of each seed, chosen before the target.
  let dec : Finset ℕ → Finset ℕ → Finset ℕ := fun T =>
    if hT : T ⊆ host M ∧ IsSidon (T : Set ℕ) ∧ T.card = firstSize M then
      Classical.choose (hr T hT.1 hT.2.1 hT.2.2)
    else fun _ => ∅
  let Ts := (host M).powersetCard (firstSize M)
  let Fs := (host M).powerset.filter fun F => (F.card : ℝ) ≤ X
  let family := ((Ts ×ˢ Fs).image fun p => p.1 ∪ p.2 ∪ dec p.1 p.2).filter
    fun C => C ⊆ host M ∧ (C.card : ℝ) ≤ 6 * w M ^ 18
  refine ⟨family, ?_, fun C hC => (mem_filter.mp hC).2, ?_⟩
  · -- The count.
    have hTs : (Ts.card : ℝ) ≤ Real.exp (2 * w M ^ 14 * (1 + 9 / 8 * Real.log (Erdos530Gap94.m M))) := by
      have := seed_choose_le hm
      simp only [Ts, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
      exact this
    have hFs : (Fs.card : ℝ) ≤ Real.exp ((X + 1) * Real.log M) := small_subsets_card hM2 hX0
    calc (family.card : ℝ) ≤ ((Ts ×ˢ Fs).card : ℝ) := by
          exact_mod_cast (card_filter_le _ _).trans card_image_le
      _ = (Ts.card : ℝ) * Fs.card := by rw [card_product]; push_cast; ring
      _ ≤ Real.exp (2 * w M ^ 14 * (1 + 9 / 8 * Real.log (Erdos530Gap94.m M))) *
            Real.exp ((X + 1) * Real.log M) :=
          mul_le_mul hTs hFs (by positivity) (by positivity)
      _ = Real.exp (firstCost M) := by
          rw [← Real.exp_add, firstCost, hXdef]
          ring_nf
  · -- Coverage.
    intro I hI hsid hIk
    obtain ⟨T, hTI, hTcard⟩ := exists_subset_card_eq (hk.trans hIk)
    have hTh : T ⊆ host M := hTI.trans hI
    have hTs : IsSidon (T : Set ℕ) := Set.IsSidon.subset hsid (coe_subset.mpr hTI)
    have hT : T ⊆ host M ∧ IsSidon (T : Set ℕ) ∧ T.card = firstSize M := ⟨hTh, hTs, hTcard⟩
    have hspec := Classical.choose_spec (hr T hT.1 hT.2.1 hT.2.2)
    have hdec : dec T = Classical.choose (hr T hT.1 hT.2.1 hT.2.2) := dif_pos hT
    have hJ : I \ T ⊆ host M \ T := sdiff_subset_sdiff hI le_rfl
    obtain ⟨F, hFJ, hFX, hJcov, hdh, hdcard⟩ := hspec (I \ T) hJ (hs.independent hTI hsid)
    rw [← hdec] at hJcov hdh hdcard
    have hFh : F ⊆ host M := hFJ.trans (hJ.trans sdiff_subset)
    refine ⟨T ∪ F ∪ dec T F, mem_filter.mpr ⟨mem_image.mpr ⟨(T, F), ?_, rfl⟩, ?_, ?_⟩, ?_⟩
    · exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hTh, hTcard⟩,
        mem_filter.mpr ⟨mem_powerset.mpr hFh, hFX⟩⟩
    · exact union_subset (union_subset hTh hFh) (hdh.trans sdiff_subset)
    · have hcard : ((T ∪ F ∪ dec T F).card : ℝ) ≤ T.card + F.card + (dec T F).card := by
        have := (card_union_le (T ∪ F) (dec T F)).trans
          (add_le_add_left (card_union_le T F) (dec T F).card)
        exact_mod_cast this
      refine hcard.trans (first_container_size hm (by rw [hTcard]) hFX ?_)
      rw [← hTcard]
      exact hdcard
    · intro x hx
      by_cases hxT : x ∈ T
      · exact mem_union_left _ (mem_union_left _ hxT)
      · rcases mem_union.mp (hJcov (mem_sdiff.mpr ⟨hx, hxT⟩)) with h | h
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h

/-- The marginal target `⌈k m⌉` is at least the seed size `⌈w^14⌉`. -/
theorem first_size_le_target {M : ℕ} (hm : Erdos530Gap94.LargeHost M) :
    firstSize M ≤ seedSize M (1 - 1024 / 10000) := by
  obtain ⟨hw, hw16⟩ := scale_facts hm
  apply Nat.ceil_mono
  have h : Real.sqrt (M : ℝ) = w M ^ 16 := hw16.symm
  rw [h]
  have hw2 : (625 / 64 : ℝ) ≤ w M ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 2)
  have h14 : w M ^ 14 * (625 / 64) ≤ w M ^ 14 * w M ^ 2 :=
    mul_le_mul_of_nonneg_left hw2 (by positivity)
  have e : w M ^ 14 * w M ^ 2 = w M ^ 16 := by ring
  nlinarith only [h14, e]

set_option maxHeartbeats 800000 in
/-- K2. At the first level, the leaf output of a Sidon target of size at least `⌈k m⌉`
in a first container has fewer than `24 m` points. -/
theorem outer_leaf_size_24 {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {C I : Finset ℕ}
    (hC : C ⊆ host M) (hCcard : (C.card : ℝ) ≤ 6 * w M ^ 18) (hIC : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) (hI : seedSize M (1 - 1024 / 10000) ≤ I.card) :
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
  have hIlo : (64 / 625 : ℝ) * x ^ 16 ≤ I.card := by
    have h1 : (1 - (1 - 1024 / 10000 : ℝ)) * Real.sqrt M ≤
        (seedSize M (1 - 1024 / 10000) : ℝ) := Nat.le_ceil _
    have e : (1 - (1 - 1024 / 10000 : ℝ)) * Real.sqrt M = 64 / 625 * x ^ 16 := by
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

/-- The log count `firstCost M + 72 w^14 (1 + log m / 4)` is at most Plan's `outerCost`,
`m^(7/8) (74 + 12·24 + (81/4 + 3·24/2) log m)`. -/
theorem outer_cost_le {M : ℕ} (hm : Erdos530Gap94.LargeHost M) :
    firstCost M + 72 * Erdos530Gap94.m M / w M ^ 2 * (1 + Real.log (Erdos530Gap94.m M) / 4) ≤
      Real.sqrt M ^ (7 / 8 : ℝ) *
        (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * Real.log (Real.sqrt M)) := by
  obtain ⟨hw, hM, -, -⟩ := first_scale hm
  obtain ⟨-, hw16⟩ := scale_facts hm
  have hw1 : 1 ≤ w M := le_trans (by norm_num) hw
  have hw0 : 0 < w M := by linarith
  have h78 : Real.sqrt (M : ℝ) ^ (7 / 8 : ℝ) = w M ^ 14 := by
    rw [Erdos530Gap94.w, ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    norm_num
  have hlogm : Real.log (Erdos530Gap94.m M) = 16 * Real.log (w M) := by
    rw [← hw16, Real.log_pow]
    push_cast
    ring
  have hlogM : Real.log M = 32 * Real.log (w M) := by
    rw [hM, Real.log_pow]
    push_cast
    ring
  have e3 : 72 * Erdos530Gap94.m M / w M ^ 2 = 72 * w M ^ 14 := by
    rw [← hw16]
    field_simp
  rw [firstCost, hlogm, hlogM, e3, h78]
  set x := w M with hx
  set l := Real.log x with hl
  have hl0 : 0 ≤ l := Real.log_nonneg hw1
  have hlx : l ≤ x := by linarith [Real.log_le_sub_one_of_pos hw0]
  have hx4 : (4096 : ℝ) ≤ x ^ 9 :=
    le_trans (by norm_num) (le_trans hw (le_self_pow₀ hw1 (by norm_num)))
  have h1 : x ^ 4 * l ^ 2 ≤ x ^ 5 * l := by
    have : l * l ≤ x * l := mul_le_mul_of_nonneg_right hlx hl0
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ x ^ 4 by positivity)
    nlinarith only [this]
  have h2 : 4096 * (x ^ 5 * l) ≤ x ^ 14 * l := by
    have := mul_le_mul_of_nonneg_left hx4 (show (0 : ℝ) ≤ x ^ 5 * l by positivity)
    nlinarith only [this]
  have h3 : l ≤ x ^ 14 := hlx.trans (le_self_pow₀ hw1 (by norm_num))
  have h0 : 0 ≤ x ^ 14 * l := by positivity
  nlinarith only [h1, h2, h3, h0, hl0]

/-- **K.** The outer cover at seed density `1/10`: containers of at most `24 m` sites for
every Sidon target of size `⌈k m⌉`, `k = 1024/10000`, with log count Plan's `outerCost`,
for every host with `m ≥ 2^512` (Plan's `LargeHost`). -/
theorem outer_cover_of_host {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    Cover M (seedSize M (1 - 1024 / 10000)) (24 * Real.sqrt M)
      (Real.sqrt M ^ (7 / 8 : ℝ) *
        (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) * Real.log (Real.sqrt M))) := by
  have hm94 : Erdos530Gap94.LargeHost M :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hm
  obtain ⟨F, hFcard, hFsub, hFcov⟩ := first_cover_ge hm94 (first_size_le_target hm94)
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
    have hlt := outer_leaf_size_24 hm hCh hCcap hIC hs hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨C, hC, mem_image.mpr
      ⟨_, mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩, rfl⟩⟩,
      hin.trans hCh, hlt.le⟩, hfol.1⟩

end

end ErdosSwarm.Erdos530Marginal
