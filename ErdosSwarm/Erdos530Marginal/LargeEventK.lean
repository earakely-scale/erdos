import ErdosSwarm.Erdos530Marginal.Main82

/-!
# The large event at retention `1/K` for Erdős #530 (S4)

`LargeEvent.large_event_of_cover` is row-locked: retention `q = 1/64`, target density
`1024/10⁴`, cap `24`, window error `10⁻⁸` and gap `3/10⁴`. This module proves the same union
bound for any deletion probability `p` with retention `b = 1 − p ∈ (0, 1)` (in particular
`b = 1/K`), target density `κ`, cap `A > 0`, window error `ε > 0` and gap `g > 0` with

  `(1 + ε) √(d(b)) + g < κ`,   `d(b) = b(2 + b³)/3`.

Its hypotheses are the conclusions of the sibling briefs, stated eventually in `M`:

* an outer cover `Cover M ⌈κ√M⌉ (A√M) (cost M)` (S2, t-25aa2667fe);
* the terminal budget for cap `A` and error `ε`: every final leaf (level `⌈M^(1/16)⌉`) of a
  container `C ⊆ [1, M]` with `|C| ≤ A√M` has `TerminalPacking` with `(|U| + 2V + D)/M < ε²`
  and record at most `r M · √M`, where `r M → 0` (S3 (i), t-fdc4498dc7);
* the leaf count at the bounded-differences rate `2g²/A`:
  `exp (cost M) · #leaves(C) · exp (−(2g²/A)√M) < 1/(M + 1)` for every such `C`
  (S3 (ii) at that rate and cost).

The proof is that of `large_event_of_cover`. The marginal window (`Main82.marginal_window`,
general in `b`) at the integer width `W = ⌈εM⌉` bounds every marginal sum by
`(1 + ε)√(d(b)) √M + √(d(b)(1 + ε))`; a surviving target of size `⌈κ√M⌉` exceeds this by
`g√M` once its record is removed; `indep_tail_of_marginals` on at most `A√M` sites gives the
tail `exp (−(2g²/A)√M)` per leaf; the union bound runs over the leaves of the cover.

* `large_event_of_mean_target`: the union bound at one `M`, from a bound on the marginal sums of the
  leaves that contain a large independent Sidon set;
* `large_event_of_mean`: the same from a bound on every marginal sum;
* `large_event_at`: the bound at one `M`, with the slack written out;
* `large_event_eventually`: eventually in `M`, for any retention `b ∈ (0, 1)`;
* `large_event_K`: the same at retention `1/K` for real `K > 1`.
-/

namespace ErdosSwarm.Erdos530Marginal.LargeEventK

open Filter Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap78 (card_le_indepNum_induce)
open ErdosSwarm.Erdos530Gap93 (leavesT followT Thresholds final_rules live_subset_of_mem_leavesT)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical Topology

noncomputable section

/-- The forbidden size `seedSize M (1 − κ)` is `⌈κ√M⌉`. -/
theorem seedSize_one_sub (M : ℕ) (κ : ℝ) : seedSize M (1 - κ) = ⌈κ * m M⌉₊ := by
  simp only [seedSize, sub_sub_cancel]

/-- `d(b) ≥ 0` for `b ≥ 0`. -/
theorem dq_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ dq b := by
  unfold dq
  have := pow_nonneg hb 3
  exact div_nonneg (mul_nonneg hb (by linarith)) (by norm_num)

/-- The integer window `⌈εM⌉` is positive. -/
theorem window_pos {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) : 0 < ⌈ε * M⌉₊ :=
  Nat.ceil_pos.mpr (mul_pos hε (by exact_mod_cast hM))

/-- The marginal window (5) at the width `W = ⌈εM⌉`, with `B/M < ε²`, bounds the marginal
sum by `(1 + ε)√d · √M + √(d(1 + ε))`. -/
theorem marginal_sum_le {M : ℕ} (hM : 0 < M) {d ε x B : ℝ} (hd : 0 ≤ d) (hε : 0 < ε)
    (hB : B / M < ε ^ 2)
    (hw : x ^ 2 ≤ d * ((M : ℝ) + ⌈ε * M⌉₊) * (1 + B / ⌈ε * M⌉₊)) :
    x ≤ (1 + ε) * Real.sqrt d * m M + Real.sqrt (d * (1 + ε)) := by
  set W := ⌈ε * M⌉₊ with hWdef
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hW' : (0 : ℝ) < W := by exact_mod_cast window_pos hM hε
  have hlo : ε * M ≤ (W : ℝ) := Nat.le_ceil _
  have hhi : (W : ℝ) < ε * M + 1 := Nat.ceil_lt_add_one (mul_pos hε hM').le
  have hfrac : B / W ≤ ε := (div_le_iff₀ hW').2 <| calc
    B ≤ ε ^ 2 * M := ((div_lt_iff₀ hM').1 hB).le
    _ = ε * (ε * M) := by ring
    _ ≤ ε * W := mul_le_mul_of_nonneg_left hlo hε.le
  have hwidth : (M : ℝ) + W ≤ (1 + ε) * M + 1 := by linarith only [hhi]
  have hsqd := Real.sq_sqrt hd
  have hsqm : m M ^ 2 = M := Real.sq_sqrt hM'.le
  have hsqc := Real.sq_sqrt (mul_nonneg hd (by linarith : (0 : ℝ) ≤ 1 + ε))
  have hcross : 0 ≤ (1 + ε) * Real.sqrt d * m M * Real.sqrt (d * (1 + ε)) := by positivity
  have e1 : ((1 + ε) * Real.sqrt d * m M) ^ 2 = (1 + ε) ^ 2 * d * M := by
    rw [mul_pow, mul_pow, hsqd, hsqm]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    x ^ 2 ≤ d * ((M : ℝ) + W) * (1 + B / W) := hw
    _ ≤ d * ((M : ℝ) + W) * (1 + ε) := by gcongr
    _ ≤ d * ((1 + ε) * M + 1) * (1 + ε) := by gcongr
    _ = (1 + ε) ^ 2 * d * M + d * (1 + ε) := by ring
    _ ≤ ((1 + ε) * Real.sqrt d * m M + Real.sqrt (d * (1 + ε))) ^ 2 := by
      nlinarith only [e1, hsqc, hcross]

/-- The bounded-differences exponent for a gap of `g √M` on at most `A √M` sites. -/
theorem tail_exponent {M : ℕ} (hM : 0 < M) {A g : ℝ} (hA : 0 < A) :
    -2 * (g * m M) ^ 2 / (A * m M) = -(2 * g ^ 2 / A) * m M := by
  have hm : m M ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hM)).ne'
  field_simp

/-- The union bound at one `M` from a bound `a` on the marginal sums. The bound is needed only for
leaves whose live set contains an independent Sidon set of at least `(κ - r) √M` sites. -/
theorem large_event_of_mean_target {M : ℕ} (hM : 0 < M) (p : unitInterval)
    {κ A g r a cost : ℝ} (hA : 0 < A) (hg : 0 < g)
    (hslack : r * m M + a + g * m M ≤ κ * m M)
    (hk : Cover M (seedSize M (1 - κ)) (A * m M) cost)
    (hrec : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), (P.fixed.card : ℝ) ≤ r * m M)
    (hmean : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ S ⊆ P.live, IsSidon (S : Set ℕ) ∧ P.graph.IsIndepSet (S : Set ℕ) ∧
          κ * m M ≤ S.card + r * m M) →
        ∀ sel, Selection P.graph P.live sel →
          ∑ v ∈ P.live, marg P.live (1 - (p : ℝ)) sel v ≤ a)
    (hleaf : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      Real.exp cost * ((leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * m M) < 1 / ((M : ℝ) + 1)) :
    (deletionLaw (host M) p).real {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} <
      1 / ((M : ℝ) + 1) := by
  obtain ⟨𝒞, hcount, hsize, hcover⟩ := hk
  let μ := deletionLaw (host M) p
  let L := ⌈m M ^ (1 / 8 : ℝ)⌉₊
  let leaves (C : Finset ℕ) := (leavesT C (Thresholds.final L)).filter fun P =>
    ∃ S : Finset ℕ, S ⊆ P.live ∧ IsSidon (S : Set ℕ) ∧ P.graph.IsIndepSet (S : Set ℕ) ∧
      κ * m M ≤ S.card + r * m M
  let t := g * m M
  let bad (P : Leaf) : Set (Mask (host M)) := {ω | a + t ≤
    ((P.graph.induce ((P.live \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  have hm0 : 0 < m M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have htarget : κ * m M ≤ (seedSize M (1 - κ) : ℝ) := by
    rw [seedSize_one_sub]
    exact Nat.le_ceil _
  have hcov : {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} ⊆
      ⋃ C ∈ 𝒞, ⋃ P ∈ leaves C, bad P := by
    rintro ω ⟨I, hI, hs, hcard⟩
    obtain ⟨C, hC, hIC⟩ := hcover I (hI.trans sdiff_subset) hs hcard.ge
    let P := (followT C (Thresholds.final L) I).1.leaf
    have hPT : P ∈ leavesT C (Thresholds.final L) :=
      mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩
    obtain ⟨hfix, hpath, hind⟩ := final_rules.path (L := L) hIC hs
    have hsurv : I \ P.fixed ⊆ P.live \ deleted (host M) ω := by
      intro x hx
      obtain ⟨hxI, hxf⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_union.mp (hpath hxI)).resolve_left hxf,
        (mem_sdiff.mp (hI hxI)).2⟩
    have hcard' : (I \ P.fixed).card + P.fixed.card = seedSize M (1 - κ) :=
      (card_sdiff_add_card_eq_card hfix).trans hcard
    have hsum : ((I \ P.fixed).card : ℝ) + P.fixed.card = seedSize M (1 - κ) := by
      exact_mod_cast hcard'
    have hfixr : (P.fixed.card : ℝ) ≤ r * m M := hrec C (hsize C hC).1 (hsize C hC).2 P hPT
    have hP : P ∈ leaves C := mem_filter.mpr ⟨hPT, I \ P.fixed,
      hsurv.trans sdiff_subset, Set.IsSidon.subset hs (by simp), hind, by
        linarith only [hfixr, hsum, htarget]⟩
    have hinde : ((I \ P.fixed).card : ℝ) ≤
        ((P.graph.induce ((P.live \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ) := by
      exact_mod_cast card_le_indepNum_induce hsurv hind
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, P, hP, ?_⟩
    change a + g * m M ≤ _
    linarith only [hfixr, hsum, hinde, htarget, hslack]
  let tail := Real.exp (-(2 * g ^ 2 / A) * m M)
  have hleafT (C : Finset ℕ) (hC : C ∈ 𝒞) (P : Leaf) (hP : P ∈ leaves C) :
      μ.real (bad P) ≤ tail := by
    obtain ⟨hChost, hCsize⟩ := hsize C hC
    obtain ⟨hPT, hS⟩ := mem_filter.mp hP
    have hPC := live_subset_of_mem_leavesT hPT
    have hU := hPC.trans hChost
    have hUsize : (P.live.card : ℝ) ≤ A * m M :=
      (by exact_mod_cast card_le_card hPC : (P.live.card : ℝ) ≤ C.card).trans hCsize
    exact (indep_tail_of_marginals hU P.graph p (t := t) (hmean C hChost hCsize P hPT hS)
      (by positivity) (by positivity) hUsize).trans_eq (congrArg Real.exp (tail_exponent hM hA))
  have hper (C : Finset ℕ) (hC : C ∈ 𝒞) :
      μ.real (⋃ P ∈ leaves C, bad P) ≤ ((leaves C).card : ℝ) * tail := calc
    _ ≤ ∑ P ∈ leaves C, μ.real (bad P) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _P ∈ leaves C, tail := sum_le_sum (hleafT C hC)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have htotal : μ.real {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} ≤
      ∑ C ∈ 𝒞, ((leaves C).card : ℝ) * tail := calc
    _ ≤ μ.real (⋃ C ∈ 𝒞, ⋃ P ∈ leaves C, bad P) := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ C ∈ 𝒞, μ.real (⋃ P ∈ leaves C, bad P) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := sum_le_sum hper
  rcases 𝒞.eq_empty_or_nonempty with he | hne
  · exact htotal.trans_lt (by simp [he]; positivity)
  obtain ⟨C, hC, hmax⟩ := 𝒞.exists_max_image (fun C => (leaves C).card) hne
  have htail0 : 0 ≤ tail := (Real.exp_pos _).le
  calc
    _ ≤ ∑ C' ∈ 𝒞, ((leaves C').card : ℝ) * tail := htotal
    _ ≤ ∑ _C' ∈ 𝒞, ((leaves C).card : ℝ) * tail := by
      exact sum_le_sum fun C' hC' =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmax C' hC') htail0
    _ = (𝒞.card : ℝ) * (((leaves C).card : ℝ) * tail) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp cost * (((leaves C).card : ℝ) * tail) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = Real.exp cost * ((leaves C).card : ℝ) * tail := (mul_assoc ..).symm
    _ ≤ Real.exp cost * ((leavesT C (Thresholds.final L)).card : ℝ) * tail := by
      have : ((leaves C).card : ℝ) ≤ (leavesT C (Thresholds.final L)).card := by
        exact_mod_cast card_filter_le _ _
      gcongr
    _ < _ := hleaf C (hsize C hC).1 (hsize C hC).2

/-- The union bound at one `M` from a bound `a` on every marginal sum. -/
theorem large_event_of_mean {M : ℕ} (hM : 0 < M) (p : unitInterval)
    {κ A g r a cost : ℝ} (hA : 0 < A) (hg : 0 < g)
    (hslack : r * m M + a + g * m M ≤ κ * m M)
    (hk : Cover M (seedSize M (1 - κ)) (A * m M) cost)
    (hmean : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (P.fixed.card : ℝ) ≤ r * m M ∧ ∀ sel, Selection P.graph P.live sel →
          ∑ v ∈ P.live, marg P.live (1 - (p : ℝ)) sel v ≤ a)
    (hleaf : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      Real.exp cost * ((leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * m M) < 1 / ((M : ℝ) + 1)) :
    (deletionLaw (host M) p).real {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} <
      1 / ((M : ℝ) + 1) :=
  large_event_of_mean_target hM p hA hg hslack hk
    (fun C hC hcard P hP => (hmean C hC hcard P hP).1)
    (fun C hC hcard P hP _ => (hmean C hC hcard P hP).2) hleaf

/-- S4 at one `M`. Retention `1 − p ∈ (0, 1)`; the record bound `r √M`, the marginal bound
of `marginal_sum_le` and the gap `g √M` fit under `κ √M` (`hslack`); the cover, terminal
budget and leaf count are those of the body of `LargeEventK`. -/
theorem large_event_at {M : ℕ} (hM : 0 < M) (p : unitInterval) (hb0 : 0 < 1 - (p : ℝ))
    (hb1 : 1 - (p : ℝ) < 1) {κ A ε g r cost : ℝ} (hA : 0 < A) (hε : 0 < ε) (hg : 0 < g)
    (hslack : r * m M + ((1 + ε) * Real.sqrt (dq (1 - (p : ℝ))) * m M +
      Real.sqrt (dq (1 - (p : ℝ)) * (1 + ε))) + g * m M ≤ κ * m M)
    (hk : Cover M (seedSize M (1 - κ)) (A * m M) cost)
    (hbudget : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧ (P.fixed.card : ℝ) ≤ r * m M)
    (hleaf : ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      Real.exp cost * ((leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * m M) < 1 / ((M : ℝ) + 1)) :
    (deletionLaw (host M) p).real {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} <
      1 / ((M : ℝ) + 1) := by
  refine large_event_of_mean hM p hA hg hslack hk (fun C hC hcard P hP => ?_) hleaf
  obtain ⟨V, D, hpack, hbud, hf⟩ := hbudget C hC hcard P hP
  exact ⟨hf, fun sel hs => marginal_sum_le hM (dq_nonneg hb0.le) hε hbud
    (Main82.marginal_window (W := ⌈ε * M⌉₊) hM ((live_subset_of_mem_leavesT hP).trans hC)
      hpack hs hb0 hb1 (window_pos hM hε))⟩

/-- **S4.** For a retention `1 − p ∈ (0, 1)`, a target density `κ`, a cap `A > 0`, a window
error `ε > 0` and a gap `g > 0` with `(1 + ε)√(d(1 − p)) + g < κ`: given eventually an outer
cover with cap `A√M` and log count `cost M` (S2), the terminal budget for cap `A` and error
`ε` with record `r M · √M`, `r M → 0` (S3 (i)), and the leaf count at the rate `2g²/A` and
that cost (S3 (ii)), eventually in `M` a surviving Sidon set of size `⌈κ√M⌉` has probability
below `1/(M + 1)`. -/
theorem large_event_eventually (p : unitInterval) (hb0 : 0 < 1 - (p : ℝ))
    (hb1 : 1 - (p : ℝ) < 1) {κ A ε g : ℝ} (hA : 0 < A) (hε : 0 < ε) (hg : 0 < g)
    (hgap : (1 + ε) * Real.sqrt (dq (1 - (p : ℝ))) + g < κ) {cost r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hcover : ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * m M) (cost M))
    (hbudget : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧ (P.fixed.card : ℝ) ≤ r M * m M)
    (hleaf : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      Real.exp (cost M) * ((leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * m M) < 1 / ((M : ℝ) + 1)) :
    ∀ᶠ M in atTop, (deletionLaw (host M) p).real
      {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} < 1 / ((M : ℝ) + 1) := by
  set s := κ - (1 + ε) * Real.sqrt (dq (1 - (p : ℝ))) - g with hsdef
  have hs : 0 < s := by linarith only [hgap]
  set c := Real.sqrt (dq (1 - (p : ℝ)) * (1 + ε))
  have hrsmall : ∀ᶠ M in atTop, r M < s / 2 := hr.eventually (gt_mem_nhds (half_pos hs))
  have hmlarge : ∀ᶠ M : ℕ in atTop, 2 * c / s ≤ m M :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hcover, hbudget, hleaf, hrsmall, hmlarge, eventually_gt_atTop 0]
    with M hk hb hl hrM hmM hM
  refine large_event_at hM p hb0 hb1 hA hε hg ?_ hk hb hl
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have h1 : r M * m M ≤ s / 2 * m M := mul_le_mul_of_nonneg_right hrM.le hm0
  have h2 : c ≤ s / 2 * m M := by
    have := mul_le_mul_of_nonneg_left hmM (half_pos hs).le
    rwa [show s / 2 * (2 * c / s) = c by field_simp] at this
  have h3 : κ * m M = ((1 + ε) * Real.sqrt (dq (1 - (p : ℝ))) + g + s) * m M := by
    rw [hsdef]; ring
  rw [h3]
  linarith only [h1, h2]

/-- **S4 at retention `1/K`.** The deletion probability `p` has `1 − p = 1/K` with `K > 1`;
otherwise as `large_event_eventually`. -/
theorem large_event_K {K : ℝ} (hK : 1 < K) (p : unitInterval) (hp : 1 - (p : ℝ) = 1 / K)
    {κ A ε g : ℝ} (hA : 0 < A) (hε : 0 < ε) (hg : 0 < g)
    (hgap : (1 + ε) * Real.sqrt (dq (1 / K)) + g < κ) {cost r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hcover : ∀ᶠ M in atTop, Cover M (seedSize M (1 - κ)) (A * m M) (cost M))
    (hbudget : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧ (P.fixed.card : ℝ) ≤ r M * m M)
    (hleaf : ∀ᶠ M in atTop, ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      Real.exp (cost M) * ((leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(2 * g ^ 2 / A) * m M) < 1 / ((M : ℝ) + 1)) :
    ∀ᶠ M in atTop, (deletionLaw (host M) p).real
      {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} < 1 / ((M : ℝ) + 1) := by
  have hK0 : 0 < K := one_pos.trans hK
  refine large_event_eventually p (by rw [hp]; positivity) (by rw [hp, div_lt_one hK0]; exact hK)
    hA hε hg (by rwa [hp]) hr hcover hbudget hleaf

end

end ErdosSwarm.Erdos530Marginal.LargeEventK
