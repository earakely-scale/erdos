import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap93.SampleCover
import ErdosSwarm.Erdos530Gap93.OuterCover

/-!
# The sampled first container and the outer cover for the 0.9295 row of Erdős #530

Briefs K1 and C2 of `PLAN.md`, with the statement of `Plan.lean`.

* K1 `sample_cover`: Gap93's `sample_cover` (`Erdos530Gap93/SampleCover.lean`, slope2
  Lemma 6) at `LargeHost` = `2^240 ≤ m` and the new target `⌈κ m⌉`, `κ = q + γ`. Only the
  exceptional count mentions the row: its numerical core `cell_numeric` uses Gap93's
  `q = 186757/216000`, and the new `q = 622049/720000` is smaller. So `cell_numeric`,
  `cell_card_lt`, `exc_card_lt` and `target_bounds` are copied with the new `q`
  (`(q - 1/1024)² > (17/16 - q²/2 + 1/4096)(129/120)` still holds: 0.7447 > 0.7412). The
  sample rate, the probability bound `prob_nonexc_le`, the representing triples, the
  signed-difference count and the sample existence are Gap93's, imported (`2^240 ≤ m`
  implies Gap93's `LargeHost`).
* C2 `outer_cover`: Gap93's `outer_cover_of_parts` (`Erdos530Gap93/OuterCover.lean`) with
  `first_leaf_count` at `L₁ = 17·2^64` (Gap103's `leaf_count_of_level` at density
  `18/L₁`) and K1.

Source: `experiments/erdos530/upper-slope2/NOTES.md` §5 and Lemma 6.
-/

namespace ErdosSwarm.Erdos530Gap9295

namespace SampleCover9295

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93.SampleCoverProof

noncomputable section

theorem q_eq9295 : q = 622049 / 720000 := by
  simp only [q, delta]; norm_num

/-- Gap93's `cell_numeric` at the new `q`: `n ≥ 12 m` sites in one cell would violate
Cauchy–Schwarz, since `(q - 1/1024)² > (17/16 - q²/2 + 1/4096)(1 + 9/120)`. -/
theorem cell_numeric9295 {mm K N n : ℝ} (hm : 4096 ≤ mm) (hk1 : q * mm ≤ K)
    (hk2 : K ≤ 9 / 10 * mm)
    (hN0 : 0 ≤ N) (hN : N ≤ 17 / 16 * mm ^ 2 - K ^ 2 / 2 + K) (hn : 12 * mm ≤ n)
    (hcs : n ^ 2 * (K - mm / 1024) ^ 2 ≤ N * (n * K + n * (n - 1))) : False := by
  rw [q_eq9295] at hk1
  have hmpos : 0 < mm := by linarith
  have hnpos : 0 < n := by linarith
  set c₀ : ℝ := (622049 / 720000 - 1 / 1024) ^ 2
  set c₁ : ℝ := 17 / 16 - (622049 / 720000) ^ 2 / 2 + 1 / 4096
  have hgap : c₁ * (129 / 120) < c₀ := by norm_num [c₀, c₁]
  have hc₁ : 0 < c₁ := by norm_num [c₁]
  have hs : (622049 / 720000 - 1 / 1024) * mm ≤ K - mm / 1024 := by linarith
  have hs0 : 0 ≤ (622049 / 720000 - 1 / 1024) * mm := by positivity
  have hs2 : c₀ * mm ^ 2 ≤ (K - mm / 1024) ^ 2 := by
    have := pow_le_pow_left₀ hs0 hs 2
    calc c₀ * mm ^ 2 = ((622049 / 720000 - 1 / 1024) * mm) ^ 2 := by ring
      _ ≤ _ := this
  have hK2 : (622049 / 720000) ^ 2 * mm ^ 2 ≤ K ^ 2 := by
    have h0 : 0 ≤ 622049 / 720000 * mm := by positivity
    have := pow_le_pow_left₀ h0 hk1 2
    calc (622049 / 720000 : ℝ) ^ 2 * mm ^ 2 = (622049 / 720000 * mm) ^ 2 := by ring
      _ ≤ _ := this
  have hKm : K ≤ mm ^ 2 / 4096 := by nlinarith
  have hN' : N ≤ c₁ * mm ^ 2 := by simp only [c₁]; nlinarith
  have hdiv : n * (K - mm / 1024) ^ 2 ≤ N * (K + n) := by
    have h1 : N * (n * K + n * (n - 1)) ≤ N * (n * (K + n)) := by
      apply mul_le_mul_of_nonneg_left _ hN0; nlinarith
    have h2 : n * (n * (K - mm / 1024) ^ 2) ≤ n * (N * (K + n)) := by nlinarith
    exact le_of_mul_le_mul_left h2 hnpos
  have hK0 : 0 ≤ K + n := by nlinarith
  have h3 : n * (c₀ * mm ^ 2) ≤ c₁ * mm ^ 2 * (K + n) := by
    calc n * (c₀ * mm ^ 2) ≤ n * (K - mm / 1024) ^ 2 := by gcongr
      _ ≤ N * (K + n) := hdiv
      _ ≤ _ := by gcongr
  have h4 : n * c₀ ≤ c₁ * (K + n) := by
    have hm2 : 0 < mm ^ 2 := by positivity
    nlinarith
  nlinarith

/-- Gap93's `cell_card_lt` at the new `q`: in a cell of width below `M/16`, fewer than
`12 m` sites are exceptional. -/
theorem cell_card_lt9295 {M : ℕ} {I B : Finset ℕ} (hI : I ⊆ host M)
    (hsid : IsSidon (I : Set ℕ))
    (hm : 4096 ≤ m M) (hk1 : q * m M ≤ I.card) (hk2 : (I.card : ℝ) ≤ 9 / 10 * m M)
    (hB : B ⊆ exc M I) (hcell : ∀ x ∈ B, ∀ y ∈ B, 16 * x < 16 * y + M) :
    (B.card : ℝ) < 12 * m M := by
  classical
  by_contra! hn
  have hBne : B.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < B.card := by linarith
    exact_mod_cast this
  have hxB (x) (hx : x ∈ B) : x ∈ host M ∧ ((reps I x).card : ℝ) < m M / 1024 := by
    obtain ⟨h1, h2⟩ := mem_filter.mp (hB hx)
    exact ⟨(mem_sdiff.mp h1).1, h2⟩
  set xmin := B.min' hBne
  set xmax := B.max' hBne
  have hmin (x) (hx : x ∈ B) : xmin ≤ x := min'_le B x hx
  have hmax (x) (hx : x ∈ B) : x ≤ xmax := le_max' B x hx
  have hxmaxB : xmax ∈ B := max'_mem B hBne
  have hxminB : xmin ∈ B := min'_mem B hBne
  have hmm := hmax xmin hxminB
  have hwidth := hcell xmax hxmaxB xmin hxminB
  let lo : ℤ := 1 - xmax
  let hi : ℤ := (M : ℤ) - xmin
  let U := Icc lo hi \ signedDiffs I
  have hT (x) (hx : x ∈ B) : avail I x ⊆ U :=
    avail_subset hI (by have := hmax x hx; omega) (by have := hmin x hx; omega)
  have hint : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (avail I x ∩ avail I y).card ≤ 1 :=
    fun x _ y _ hxy => avail_inter_le hsid hxy
  have hq : (1 : ℝ) / 1024 < q := by rw [q_eq9295]; norm_num
  have hs0 : 0 ≤ (I.card : ℝ) - m M / 1024 := by nlinarith
  have hs : ∀ x ∈ B, (I.card : ℝ) - m M / 1024 ≤ (avail I x).card := by
    intro x hx
    have h1 : (I.card : ℝ) ≤ (avail I x).card + (reps I x).card := by
      exact_mod_cast card_le_avail I x
    have := (hxB x hx).2
    linarith
  have hk : ∀ x ∈ B, ((avail I x).card : ℝ) ≤ I.card :=
    fun x _ => by exact_mod_cast avail_card_le I x
  have hcs := family_cs hT hint hs0 hs hk
  have hsub : ((signedDiffs I).filter fun d => 1 - (xmax : ℤ) ≤ d ∧ d ≤ (M : ℤ) - xmax) ⊆
      Icc lo hi ∩ signedDiffs I := by
    intro d hd
    obtain ⟨hd1, hd2, hd3⟩ := mem_filter.mp hd
    exact mem_inter.mpr ⟨mem_Icc.mpr ⟨hd2, by omega⟩, hd1⟩
  have hsc := signed_count hI hsid (hxB xmax hxmaxB).1
  have hsplit := card_sdiff_add_card_inter (Icc lo hi) (signedDiffs I)
  have hIcc : ((Icc lo hi).card : ℤ) = M + xmax - xmin := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    omega
  have hIccR : ((Icc lo hi).card : ℝ) = M + xmax - xmin := by
    have h : (((Icc lo hi).card : ℤ) : ℝ) = ((M + xmax - xmin : ℤ) : ℝ) := by rw [hIcc]
    push_cast at h
    exact h
  have hsubR : (((signedDiffs I).filter fun d => 1 - (xmax : ℤ) ≤ d ∧ d ≤ (M : ℤ) - xmax).card : ℝ)
      ≤ (Icc lo hi ∩ signedDiffs I).card := by exact_mod_cast card_le_card hsub
  have hsplitR : (U.card : ℝ) + (Icc lo hi ∩ signedDiffs I).card = (Icc lo hi).card := by
    exact_mod_cast hsplit
  have hwidthR : (16 : ℝ) * xmax < 16 * xmin + M := by exact_mod_cast hwidth
  have hMsq : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hN : (U.card : ℝ) ≤ 17 / 16 * m M ^ 2 - (I.card : ℝ) ^ 2 / 2 + I.card := by
    rw [← hMsq]
    linarith
  exact cell_numeric9295 hm hk1 hk2 (Nat.cast_nonneg _) hN hn hcs

/-- Gap93's `exc_card_lt` at the new `q`: splitting the host into 16 cells of width `M/16`
gives fewer than `192 m` exceptional sites. -/
theorem exc_card_lt9295 {M : ℕ} {I : Finset ℕ} (hI : I ⊆ host M) (hsid : IsSidon (I : Set ℕ))
    (hm : 4096 ≤ m M) (hk1 : q * m M ≤ I.card) (hk2 : (I.card : ℝ) ≤ 9 / 10 * m M) :
    ((exc M I).card : ℝ) < 192 * m M := by
  classical
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp [m] at hm; linarith
    · exact h
  have hhost {x : ℕ} (hx : x ∈ exc M I) : 1 ≤ x ∧ x ≤ M :=
    mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
  let f : ℕ → ℕ := fun x => 16 * (x - 1) / M
  have hmaps : ∀ x ∈ exc M I, f x ∈ range 16 := by
    intro x hx
    have := hhost hx
    simp only [mem_range, f]
    apply Nat.div_lt_of_lt_mul
    omega
  have hcellb : ∀ j ∈ range 16, (((exc M I).filter fun x => f x = j).card : ℝ) < 12 * m M := by
    intro j _
    apply cell_card_lt9295 hI hsid hm hk1 hk2 (filter_subset _ _)
    intro x hx y hy
    obtain ⟨hxe, hfx⟩ := mem_filter.mp hx
    obtain ⟨hye, hfy⟩ := mem_filter.mp hy
    have hx1 := hhost hxe
    have hy1 := hhost hye
    have a1 : 16 * (x - 1) < j * M + M := by
      have := Nat.lt_div_mul_add (a := 16 * (x - 1)) hM
      simp only [f] at hfx
      rw [hfx] at this
      exact this
    have a2 : j * M ≤ 16 * (y - 1) := by
      have := Nat.div_mul_le_self (16 * (y - 1)) M
      simp only [f] at hfy
      rw [hfy] at this
      exact this
    generalize j * M = t at a1 a2
    omega
  have hsum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by norm_num)) hcellb
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- `q m ≤ target ≤ 9m/10`, since `target = ⌈κ m⌉` with `q ≤ κ ≤ 9/10 - 1/100`. -/
theorem target_bounds9295 {M : ℕ} (hm : LargeHost M) :
    q * m M ≤ target M ∧ (target M : ℝ) ≤ 9 / 10 * m M := by
  have hx : (2 : ℝ) ^ 240 ≤ m M := hm
  have hk : (1 - (1 - kappa)) * Real.sqrt M = kappa * m M := by ring
  have hkq : q ≤ kappa := by rw [kappa]; norm_num [gamma]
  have hk9 : kappa ≤ 9 / 10 - 1 / 100 := by rw [kappa, q_eq9295]; norm_num [gamma]
  have hk0 : 0 ≤ kappa * m M := by
    have : 0 ≤ kappa := le_trans (by rw [q_eq9295]; norm_num) hkq
    positivity
  have hc := Nat.le_ceil (kappa * m M)
  have hc' := Nat.ceil_lt_add_one hk0
  unfold target seedSize
  rw [hk]
  constructor
  · nlinarith
  · nlinarith

/-- `2^240 ≤ m` implies Gap93's `LargeHost` (`2^166 ≤ m`). -/
theorem largeHost93 {M : ℕ} (hm : LargeHost M) : Erdos530Gap93.LargeHost M :=
  le_trans (by norm_num) (show (2 : ℝ) ^ 240 ≤ m M from hm)

end

end SampleCover9295

open Finset ErdosSwarm.Erdos530Gap SampleCover9295
open ErdosSwarm.Erdos530Gap93.SampleCoverProof (exc rate_facts prob_nonexc_le
  exists_small_sample)
open ErdosSwarm.Erdos530Gap93 (sampleCost sampleRate capA)
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (leaves)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

/-- K1 (slope2 Lemma 6) at `2^240 ≤ m`. A `p`-sample `T` of a target-size subset of `I`
excludes every non-exceptional outside point, so `extension M T` holds `I` and has fewer
than `target + 192 m ≤ 193 m` points. Gap94's `small_subsets_card` counts the samples. -/
theorem sample_cover {M : ℕ} (hm : LargeHost M) :
    Cover M (target M) (193 * m M) (sampleCost M) := by
  classical
  have hm93 := largeHost93 hm
  obtain ⟨hp0, hp1, -⟩ := rate_facts hm93
  obtain ⟨hk1, hk2⟩ := target_bounds9295 hm
  have hx : (2 : ℝ) ^ 240 ≤ m M := hm
  have hx0 : 0 < m M := lt_of_lt_of_le (by positivity) hx
  have hm4 : 4096 ≤ m M := le_trans (by norm_num) hx
  have hMx : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hM2 : (2 : ℝ) < M := by rw [hMx]; nlinarith
  have hM2n : 2 ≤ M := by exact_mod_cast hM2.le
  let pu : unitInterval := ⟨sampleRate M, hp0.le, hp1⟩
  let Ts := (host M).powerset.filter fun T => (T.card : ℝ) ≤ (⌊2 * sampleRate M * m M⌋₊ : ℝ)
  let family := (Ts.image (extension M)).filter fun C => C ⊆ host M ∧ (C.card : ℝ) ≤ 193 * m M
  refine ⟨family, ?_, fun C hC => (mem_filter.mp hC).2, ?_⟩
  · calc (family.card : ℝ) ≤ (Ts.card : ℝ) := by
          exact_mod_cast (card_filter_le _ _).trans card_image_le
      _ ≤ Real.exp (((⌊2 * sampleRate M * m M⌋₊ : ℝ) + 1) * Real.log M) :=
          Erdos530Gap94.small_subsets_card hM2n (Nat.cast_nonneg _)
      _ = Real.exp (sampleCost M) := rfl
  · intro I hI hsid hIk
    obtain ⟨J, hJI, hJcard⟩ := exists_subset_card_eq hIk
    have hJh : J ⊆ host M := hJI.trans hI
    have hJs : IsSidon (J : Set ℕ) := Set.IsSidon.subset hsid (coe_subset.mpr hJI)
    have hJk1 : q * m M ≤ J.card := by rw [hJcard]; exact hk1
    have hJk2 : (J.card : ℝ) ≤ 9 / 10 * m M := by rw [hJcard]; exact hk2
    have hexc := exc_card_lt9295 hJh hJs hm4 hJk1 hJk2
    have hY : (host M \ J) \ exc M J ⊆ host M := sdiff_subset.trans sdiff_subset
    have hprob : ∀ x ∈ (host M \ J) \ exc M J,
        (deletionLaw J pu).real {ω | x ∈ extension M (deleted J ω)} ≤ 1 / (M : ℝ) ^ 2 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      obtain ⟨hxh, hxJ⟩ := mem_sdiff.mp hx1
      exact prob_nonexc_le hm93 pu rfl hJs hxh hxJ hx2
    have hJm : (J.card : ℝ) ≤ m M := by linarith
    obtain ⟨T, hTJ, hTcard, hTY⟩ := exists_small_sample pu hM2 hx0 hp0 hJm hY hprob
    have hTh : T ⊆ host M := hTJ.trans hJh
    refine ⟨extension M T, mem_filter.mpr ⟨mem_image.mpr ⟨T, ?_, rfl⟩, filter_subset _ _, ?_⟩, ?_⟩
    · refine mem_filter.mpr ⟨mem_powerset.mpr hTh, ?_⟩
      exact_mod_cast Nat.le_floor hTcard
    · have hsub : extension M T ⊆ J ∪ exc M J := by
        intro x hx
        have hxh : x ∈ host M := (mem_filter.mp hx).1
        by_contra hn
        rw [mem_union, not_or] at hn
        exact hTY x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxh, hn.1⟩, hn.2⟩) hx
      have hc : ((extension M T).card : ℝ) ≤ J.card + (exc M J).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith
    · intro x hxI
      exact mem_filter.mpr ⟨hI hxI, Set.IsSidon.subset hsid
        (coe_subset.mpr (insert_subset hxI (hTJ.trans hJI)))⟩

/-- At level `L₁ = 17·2^64`, a container of size at most `193 m` has at most
`exp (f₁ m (1 + log (L₁/18)))` leaves (Gap93's `first_leaf_count` with the new `L₁`). -/
theorem first_leaf_count {M : ℕ} {C : Finset ℕ} (hC : (C.card : ℝ) ≤ 193 * m M) :
    ((leaves C firstLevel).card : ℝ) ≤
      Real.exp (firstFrac * m M * (1 + Real.log (firstLevel / 18))) := by
  have hL : (18 : ℝ) ≤ firstLevel := by norm_num [firstLevel]
  have hL0 : (0 : ℝ) < firstLevel := by linarith
  have hr : (0 : ℝ) < 18 / firstLevel := by positivity
  have hr1 : (18 : ℝ) / firstLevel ≤ 1 := (div_le_one hL0).mpr hL
  have h18 : (18 : ℝ) ≤ 18 / firstLevel * firstLevel := by rw [div_mul_cancel₀ _ hL0.ne']
  refine (Erdos530Gap103.leaf_count_of_level C (by norm_num [firstLevel]) hr hr1 h18).trans ?_
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (18 / firstLevel) = -Real.log ((firstLevel : ℝ) / 18) := by
    rw [← Real.log_inv, inv_div]
  have hlog0 : 0 ≤ Real.log ((firstLevel : ℝ) / 18) :=
    Real.log_nonneg ((one_le_div (by norm_num)).mpr hL)
  have hcard : 18 / (firstLevel : ℝ) * C.card ≤ firstFrac * m M :=
    calc 18 / (firstLevel : ℝ) * C.card ≤ 18 / firstLevel * (193 * m M) :=
          mul_le_mul_of_nonneg_left hC hr.le
      _ = firstFrac * m M := by rw [firstFrac]; ring
  rw [hlog, sub_neg_eq_add]
  exact mul_le_mul_of_nonneg_right hcard (by linarith)

/-- C2. Union of the narrow first-refinement outputs over the sample containers of K1
(Gap93's `outer_cover_of_parts` with `sample_cover` and `first_leaf_count` above). -/
theorem outer_cover (h : FirstLeafSize) : OuterCover := by
  intro M hm
  obtain ⟨F, hFcard, hFsub, hFcov⟩ := sample_cover hm
  set X := firstFrac * m M * (1 + Real.log ((firstLevel : ℝ) / 18)) with hX
  let out : Finset ℕ → Finset (Finset ℕ) := fun C =>
    (leaves C firstLevel).image fun P => P.fixed ∪ P.live
  let family := (F.biUnion out).filter fun D => D ⊆ host M ∧ (D.card : ℝ) ≤ capA * m M
  refine ⟨family, ?_, fun D hD => (mem_filter.mp hD).2, ?_⟩
  · have hleaf : ∀ C ∈ F, ((out C).card : ℝ) ≤ Real.exp X := fun C hC =>
      (Nat.cast_le.mpr card_image_le).trans (first_leaf_count (hFsub C hC).2)
    calc (family.card : ℝ) ≤ (F.biUnion out).card := by exact_mod_cast card_filter_le _ _
      _ ≤ ∑ C ∈ F, ((out C).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _C ∈ F, Real.exp X := sum_le_sum hleaf
      _ = F.card * Real.exp X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (sampleCost M) * Real.exp X :=
        mul_le_mul_of_nonneg_right hFcard (Real.exp_pos _).le
      _ = Real.exp (sampleCost M + X) := by rw [← Real.exp_add]
  · intro I hI hs hk
    obtain ⟨C, hC, hIC⟩ := hFcov I hI hs hk
    obtain ⟨hCh, hCcap⟩ := hFsub C hC
    obtain ⟨_, _, hfol, hin, _, _⟩ :=
      refinement_path C I firstLevel (by norm_num [firstLevel]) hIC hs
    have hlt := h hm hCh hCcap hIC hs hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨C, hC, mem_image.mpr
      ⟨_, mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩, rfl⟩⟩,
      hin.trans hCh, hlt.le⟩, hfol.1⟩

end

end ErdosSwarm.Erdos530Gap9295
