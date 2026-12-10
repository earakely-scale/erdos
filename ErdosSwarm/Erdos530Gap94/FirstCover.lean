import ErdosSwarm.Erdos530Gap94.GraphRecords

/-!
# The first cover of the 47/50 plan for Erdős #530

Brief S3 of `PLAN.md`. For every Sidon target `I` of size at least `⌈4m/5⌉` choose a seed
`T ⊆ I` of size `h = ⌈w^14⌉`. The rest `I \ T` is independent in the seed graph (S1), so the
seed's decoder (S2) gives a small positive-answer set `F` and a remainder covering it. The
container is `T ∪ F ∪ decode F`. Its size is at most `h + (1 + 4 w^4 log M) + 4M/h ≤ 6 w^18`.
The family is indexed by the pairs `(T, F)`. The binomial cost of the seed is
`log C(M, h) ≤ h (1 + log (M/h)) ≤ 2 w^14 (1 + 9/8 log m)`, and the sets of size at most
`1 + 4 w^4 log M` number fewer than `M^(2 + 4 w^4 log M)`.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open scoped Classical

noncomputable section

/-- The seed size, the host size and the scale `w` are linked by `h ≈ w^14`, `M = w^32`. -/
theorem first_scale {M : ℕ} (hm : LargeHost M) :
    (2 : ℝ) ^ 14 ≤ w M ∧ (M : ℝ) = w M ^ 32 ∧ w M ^ 14 ≤ firstSize M ∧
      (firstSize M : ℝ) ≤ w M ^ 14 + 1 := by
  obtain ⟨hw, hw16⟩ := scale_facts hm
  have hM : (M : ℝ) = w M ^ 32 := by
    rw [show (32 : ℕ) = 16 * 2 from rfl, pow_mul, hw16, m, Real.sq_sqrt (Nat.cast_nonneg M)]
  have hw0 : 0 ≤ w M ^ 14 := by positivity
  exact ⟨hw, hM, Nat.le_ceil _, (Nat.ceil_lt_add_one hw0).le⟩

/-- The binomial cost of a seed of size `h = ⌈w^14⌉` in the host. -/
theorem seed_choose_le {M : ℕ} (hm : LargeHost M) :
    ((M.choose (firstSize M) : ℕ) : ℝ) ≤
      Real.exp (2 * w M ^ 14 * (1 + 9 / 8 * Real.log (m M))) := by
  obtain ⟨hw, hM, hh1, hh2⟩ := first_scale hm
  obtain ⟨_, hw16⟩ := scale_facts hm
  set h := firstSize M
  have hw1 : 1 ≤ w M := le_trans (by norm_num) hw
  have hw0 : 0 < w M := by linarith
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
  have hlogw : 0 ≤ Real.log (w M) := Real.log_nonneg hw1
  -- `C(M, h) ≤ M^h / h! = (M/h)^h · h^h/h! ≤ (w^18)^h · e^h`.
  have hratio : (M : ℝ) / h ≤ w M ^ 18 := by
    rw [div_le_iff₀ hh0, hM]
    calc w M ^ 32 = w M ^ 18 * w M ^ 14 := by ring
      _ ≤ w M ^ 18 * h := mul_le_mul_of_nonneg_left hh1 (by positivity)
  have hfac : (h : ℝ) ^ h / (h.factorial : ℝ) ≤ Real.exp h :=
    Real.pow_div_factorial_le_exp _ hh0.le h
  have hfac0 : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  have h1 : ((M.choose h : ℕ) : ℝ) ≤ (M : ℝ) ^ h / (h.factorial : ℝ) := Nat.choose_le_pow_div h M
  have h2 : (M : ℝ) ^ h / (h.factorial : ℝ) = ((M : ℝ) / h) ^ h * ((h : ℝ) ^ h / h.factorial) := by
    rw [div_pow]
    field_simp
  have h3 : ((M : ℝ) / h) ^ h ≤ Real.exp (h * (18 * Real.log (w M))) := by
    rw [show (h : ℝ) * (18 * Real.log (w M)) = Real.log ((w M ^ 18) ^ h) by
      rw [Real.log_pow, Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hratio h
  have hlogm : Real.log (m M) = 16 * Real.log (w M) := by
    rw [← hw16, Real.log_pow]
    push_cast
    ring
  calc ((M.choose h : ℕ) : ℝ) ≤ ((M : ℝ) / h) ^ h * ((h : ℝ) ^ h / h.factorial) := h1.trans h2.le
    _ ≤ Real.exp (h * (18 * Real.log (w M))) * Real.exp h :=
        mul_le_mul h3 hfac (by positivity) (by positivity)
    _ = Real.exp (h * (1 + 18 * Real.log (w M))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 * w M ^ 14 * (1 + 9 / 8 * Real.log (m M))) := by
        apply Real.exp_le_exp.mpr
        rw [hlogm]
        have hw14 : 1 ≤ w M ^ 14 := one_le_pow₀ hw1
        have : (h : ℝ) ≤ 2 * w M ^ 14 := by linarith
        calc (h : ℝ) * (1 + 18 * Real.log (w M)) ≤ 2 * w M ^ 14 * (1 + 18 * Real.log (w M)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring

/-- Subsets of the host of size at most `X` number at most `M^(X+1)`, for `X ≥ 0`. -/
theorem small_subsets_card {M : ℕ} (hM : 2 ≤ M) {X : ℝ} (hX : 0 ≤ X) :
    (((host M).powerset.filter fun F => (F.card : ℝ) ≤ X).card : ℝ) ≤
      Real.exp ((X + 1) * Real.log M) := by
  set K := ⌊X⌋₊
  have hsub : ((host M).powerset.filter fun F => (F.card : ℝ) ≤ X) ⊆
      (range (K + 1)).biUnion fun j => (host M).powersetCard j := by
    intro F hF
    obtain ⟨hFp, hFX⟩ := mem_filter.mp hF
    refine mem_biUnion.mpr ⟨F.card, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hFX)), ?_⟩
    exact mem_powersetCard.mpr ⟨mem_powerset.mp hFp, rfl⟩
  have hnat : ((host M).powerset.filter fun F => (F.card : ℝ) ≤ X).card < M ^ (K + 1) := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ j ∈ range (K + 1), ((host M).powersetCard j).card := card_biUnion_le
      _ = ∑ j ∈ range (K + 1), M.choose j := by
          simp only [card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ ∑ j ∈ range (K + 1), M ^ j := sum_le_sum fun j _ => Nat.choose_le_pow M j
      _ < M ^ (K + 1) := Nat.geomSum_lt hM fun j hj => mem_range.mp hj
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  calc _ ≤ ((M ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hnat.le
    _ = Real.exp ((K + 1 : ℕ) * Real.log M) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
        push_cast
        ring
    _ ≤ Real.exp ((X + 1) * Real.log M) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hlogM
        push_cast
        linarith [Nat.floor_le hX]

/-- The container size: `h + (1 + 4 w^4 log M) + 4M/h ≤ 6 w^18`. -/
theorem first_container_size {M : ℕ} (hm : LargeHost M) {a b c : ℝ}
    (ha : a ≤ firstSize M) (hb : b ≤ 1 + 4 * w M ^ 4 * Real.log M)
    (hc : c ≤ 4 * M / (firstSize M : ℝ)) : a + b + c ≤ 6 * w M ^ 18 := by
  obtain ⟨hw, hM, hh1, hh2⟩ := first_scale hm
  have hw1 : 1 ≤ w M := le_trans (by norm_num) hw
  have hw0 : 0 < w M := by linarith
  have hh0 : (0 : ℝ) < firstSize M := lt_of_lt_of_le (by positivity) hh1
  have hc' : c ≤ 4 * w M ^ 18 := by
    refine hc.trans ?_
    rw [div_le_iff₀ hh0, hM]
    calc 4 * w M ^ 32 = 4 * w M ^ 18 * w M ^ 14 := by ring
      _ ≤ 4 * w M ^ 18 * firstSize M := mul_le_mul_of_nonneg_left hh1 (by positivity)
  have hlog : Real.log M ≤ 32 * w M := by
    rw [hM, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hw0]
  have hb' : b ≤ 1 + 128 * w M ^ 5 := by
    refine hb.trans ?_
    have : 4 * w M ^ 4 * Real.log M ≤ 4 * w M ^ 4 * (32 * w M) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    nlinarith only [this]
  -- `w^14 + 2 + 128 w^5 ≤ 2 w^18` since `w ≥ 2^14`.
  have hw4 : (2 : ℝ) ^ 56 ≤ w M ^ 4 := by
    calc (2 : ℝ) ^ 56 = ((2 : ℝ) ^ 14) ^ 4 := by norm_num
      _ ≤ w M ^ 4 := pow_le_pow_left₀ (by norm_num) hw 4
  have hw13 : (2 : ℝ) ^ 182 ≤ w M ^ 13 := by
    calc (2 : ℝ) ^ 182 = ((2 : ℝ) ^ 14) ^ 13 := by norm_num
      _ ≤ w M ^ 13 := pow_le_pow_left₀ (by norm_num) hw 13
  have hw18 : 1 ≤ w M ^ 18 := one_le_pow₀ hw1
  have e1 : w M ^ 14 * 4 ≤ w M ^ 18 := by
    have := mul_le_mul_of_nonneg_left (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 56) hw4) (by positivity : 0 ≤ w M ^ 14)
    calc w M ^ 14 * 4 ≤ w M ^ 14 * w M ^ 4 := this
      _ = w M ^ 18 := by ring
  have e2 : 128 * w M ^ 5 * 4 ≤ w M ^ 18 := by
    have := mul_le_mul_of_nonneg_left (le_trans (by norm_num : (512 : ℝ) ≤ 2 ^ 182) hw13) (by positivity : 0 ≤ w M ^ 5)
    calc 128 * w M ^ 5 * 4 = w M ^ 5 * 512 := by ring
      _ ≤ w M ^ 5 * w M ^ 13 := this
      _ = w M ^ 18 := by ring
  have hw18' : 4 ≤ w M ^ 18 := by
    have := one_le_pow₀ (n := 14) hw1
    linarith
  linarith

/-- S3 with the decoder hypothesis (the body of `GraphRecords` at `M`) written out. -/
theorem first_cover_of (hs : SeedFacts) {M : ℕ} (hm : LargeHost M)
    (hr : ∀ T ⊆ host M, IsSidon (T : Set ℕ) → T.card = firstSize M →
      ∃ decode : Finset ℕ → Finset ℕ, ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
        ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
          J ⊆ F ∪ decode F ∧ decode F ⊆ host M \ T ∧
          ((decode F).card : ℝ) ≤ 4 * M / (T.card : ℝ)) :
    Cover M (outerSize M) (6 * w M ^ 18) (firstCost M) := by
  obtain ⟨hw, hM, hh1, hh2⟩ := first_scale hm
  obtain ⟨_, hw16⟩ := scale_facts hm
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
    have hTs : (Ts.card : ℝ) ≤ Real.exp (2 * w M ^ 14 * (1 + 9 / 8 * Real.log (m M))) := by
      have := seed_choose_le hm
      simp only [Ts, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
      exact this
    have hFs : (Fs.card : ℝ) ≤ Real.exp ((X + 1) * Real.log M) := small_subsets_card hM2 hX0
    calc (family.card : ℝ) ≤ ((Ts ×ˢ Fs).card : ℝ) := by
          exact_mod_cast (card_filter_le _ _).trans card_image_le
      _ = (Ts.card : ℝ) * Fs.card := by rw [card_product]; push_cast; ring
      _ ≤ Real.exp (2 * w M ^ 14 * (1 + 9 / 8 * Real.log (m M))) *
            Real.exp ((X + 1) * Real.log M) :=
          mul_le_mul hTs hFs (by positivity) (by positivity)
      _ = Real.exp (firstCost M) := by
          rw [← Real.exp_add, firstCost, hXdef]
          ring_nf
  · -- Coverage.
    intro I hI hsid hIk
    have hhk : firstSize M ≤ I.card := by
      refine le_trans (Nat.ceil_mono ?_) hIk
      rw [← hw16]
      have hw2 : (5 / 4 : ℝ) ≤ w M ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 2)
      have : w M ^ 14 * (5 / 4) ≤ w M ^ 14 * w M ^ 2 :=
        mul_le_mul_of_nonneg_left hw2 (by positivity)
      nlinarith only [this]
    obtain ⟨T, hTI, hTcard⟩ := exists_subset_card_eq hhk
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

/-- S3. Count size-h seeds and positive-answer sets, then take their decoded unions. -/
theorem first_cover (_hs : SeedFacts) (_hr : GraphRecords) {M : ℕ} (_hm : LargeHost M) :
    Cover M (outerSize M) (6 * w M ^ 18) (firstCost M) :=
  first_cover_of _hs _hm (_hr _hm)

end

end ErdosSwarm.Erdos530Gap94
