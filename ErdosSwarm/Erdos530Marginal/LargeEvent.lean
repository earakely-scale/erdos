import ErdosSwarm.Erdos530Gap93.LargeEvent
import ErdosSwarm.Erdos530Marginal.Host
import ErdosSwarm.Erdos530Marginal.IndepTail
import ErdosSwarm.Erdos530Marginal.LeafCount
import ErdosSwarm.Erdos530Marginal.TerminalBudget

/-!
# The surviving Sidon target at retention `1/64` in Erdős #530

The marginal window at the integer width `⌈ε M⌉` bounds the mean independence number
of a final leaf. A surviving target exceeds that mean by at least `(3/10000) √M`
after its record is removed. The union bound counts the leaves of every outer container.
See “Explicit finite rows” in `experiments/erdos530/upper-push/NOTES.md` and the
container union bound in Phal and Gemini, §5.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap78 (card_le_indepNum_induce)
open ErdosSwarm.Erdos530Gap93 (leavesT followT Thresholds final_rules live_subset_of_mem_leavesT)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

theorem LargeHost.sqrt_pos {M : ℕ} (hm : LargeHost M) : 0 < m M :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ 512) hm

/-- The integer window is positive and lies between `ε M` and `2 ε M`. -/
theorem window_width_bounds {M : ℕ} (hm : LargeHost M) :
    let W := ⌈eps * M⌉₊
    0 < W ∧ eps * M ≤ (W : ℝ) ∧ (W : ℝ) ≤ 2 * eps * M := by
  have hroot : (10000 : ℝ) ≤ m M := calc
    (10000 : ℝ) ≤ 2 ^ 14 := by norm_num
    _ ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ _ := hm
  have hscale : 1 ≤ eps * M := calc
    1 = eps * (10000 : ℝ) ^ 2 := by norm_num [eps]
    _ ≤ eps * m M ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hroot 2) (by norm_num [eps])
    _ = eps * M := by rw [m, Real.sq_sqrt (Nat.cast_nonneg M)]
  refine ⟨Nat.ceil_pos.mpr (by linarith), Nat.le_ceil _, ?_⟩
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hscale), hscale]

/-- Equation (5) at the rounded width gives a rational upper bound for the marginal sum. -/
theorem marginal_sum_le_of_window {M : ℕ} (hm : LargeHost M) {x B : ℝ}
    (hB : B / M < eps ^ 2)
    (hw : let W := ⌈eps * M⌉₊
          x ^ 2 ≤ dq q * ((M : ℝ) + W) * (1 + B / W)) :
    x ≤ (10207 / 100000 : ℝ) * m M := by
  let W := ⌈eps * M⌉₊
  obtain ⟨hW, hlo, hhi⟩ := window_width_bounds hm
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hM := Real.sqrt_pos.mp hm.sqrt_pos
  have he : 0 ≤ eps := by norm_num [eps]
  have hd : 0 ≤ dq q := by norm_num [dq, q, delta]
  have hfrac : B / W ≤ eps := (div_le_iff₀ hW').2 <| calc
    B ≤ eps ^ 2 * M := ((div_lt_iff₀ hM).1 hB).le
    _ = eps * (eps * M) := by ring
    _ ≤ eps * W := mul_le_mul_of_nonneg_left hlo he
  have hwidth : (M : ℝ) + W ≤ (1 + 2 * eps) * M := by linarith only [hhi]
  have hcoef : dq q * (1 + 2 * eps) * (1 + eps) ≤ (10207 / 100000 : ℝ) ^ 2 := by
    norm_num [dq, q, delta, eps]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    x ^ 2 ≤ dq q * ((M : ℝ) + W) * (1 + B / W) := hw
    _ ≤ dq q * ((M : ℝ) + W) * (1 + eps) := by gcongr
    _ ≤ dq q * ((1 + 2 * eps) * M) * (1 + eps) := by gcongr
    _ = (dq q * (1 + 2 * eps) * (1 + eps)) * M := by ring
    _ ≤ (10207 / 100000 : ℝ) ^ 2 * M := mul_le_mul_of_nonneg_right hcoef hM.le
    _ = ((10207 / 100000 : ℝ) * m M) ^ 2 := by
      rw [mul_pow, m, Real.sq_sqrt hM.le]

private theorem record_add_threshold_le {M : ℕ} (hm : LargeHost M) {f : ℝ}
    (hf : f ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M) :
    f + ((10207 / 100000 : ℝ) * m M + (3 / 10000 : ℝ) * m M) ≤ target M := by
  have hlevel : (10 ^ 8 : ℝ) ≤ m M ^ (1 / 8 : ℝ) := calc
    (10 ^ 8 : ℝ) ≤ ((2 : ℝ) ^ 512) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hm (by norm_num)
  have hfrac : 12 * 24 / m M ^ (1 / 8 : ℝ) ≤ 1 / 100000 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hlevel)).2
    linarith only [hlevel]
  have htarget : kappa * m M ≤ (target M : ℝ) := by
    simpa only [target, seedSize, sub_sub_cancel] using Nat.le_ceil (kappa * m M)
  have hm0 := Real.sqrt_nonneg (M : ℝ)
  unfold kappa at htarget
  linarith only [hf, mul_le_mul_of_nonneg_right hfrac hm0, htarget, hm0]

/-- The bounded-differences exponent for a gap of `(3/10000) m` on at most `24 m` sites. -/
theorem leaf_tail_exponent {M : ℕ} (hm : LargeHost M) :
    -2 * ((3 / 10000 : ℝ) * m M) ^ 2 / (24 * m M) =
      -(3 / 400000000 : ℝ) * m M := by
  field_simp [hm.sqrt_pos.ne']
  ring

/-- A surviving target has probability below the exact-size mass threshold on a large host
with an outer cover, the terminal budget and the marginal window bound. -/
theorem large_event_of_cover {M : ℕ} (hm : LargeHost M)
    (hk : Cover M (target M) (24 * m M) (outerCost M)) (hb : TerminalBudget)
    (hwin : ∀ {G U V D sel}, U ⊆ host M → TerminalPacking M G U V D → Selection G U sel →
      ∀ W : ℕ, 0 < W → (∑ v ∈ U, marg U q sel v) ^ 2 ≤
        dq q * (M + W) * (1 + (U.card + 2 * V + D) / W)) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  obtain ⟨𝒞, hcount, hsize, hcover⟩ := hk
  let μ := deletionLaw (host M) delta
  let L := ⌈m M ^ (1 / 8 : ℝ)⌉₊
  let leaves (C : Finset ℕ) := leavesT C (Thresholds.final L)
  let a := (10207 / 100000 : ℝ) * m M
  let t := (3 / 10000 : ℝ) * m M
  let bad (P : Leaf) : Set (Mask (host M)) := {ω | a + t ≤
    ((P.graph.induce ((P.live \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  have hrec {C : Finset ℕ} (hC : C ∈ 𝒞) (P : Leaf) (hP : P ∈ leaves C) :
      (P.fixed.card : ℝ) ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M := by
    obtain ⟨_, _, _, _, hf⟩ := hb hm (hsize C hC).1 (hsize C hC).2 P hP
    exact hf
  have hcov : {ω | containsSidon (survivors M ω) (target M)} ⊆
      ⋃ C ∈ 𝒞, ⋃ P ∈ leaves C, bad P := by
    rintro ω ⟨I, hI, hs, hcard⟩
    obtain ⟨C, hC, hIC⟩ := hcover I (hI.trans sdiff_subset) hs hcard.ge
    let P := (followT C (Thresholds.final L) I).1.leaf
    have hP : P ∈ leaves C :=
      mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩
    obtain ⟨hfix, hpath, hind⟩ := final_rules.path (L := L) hIC hs
    have hsurv : I \ P.fixed ⊆ P.live \ deleted (host M) ω := by
      intro x hx
      obtain ⟨hxI, hxf⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_union.mp (hpath hxI)).resolve_left hxf,
        (mem_sdiff.mp (hI hxI)).2⟩
    have hcard' : (I \ P.fixed).card + P.fixed.card = target M :=
      (card_sdiff_add_card_eq_card hfix).trans hcard
    have hneed := record_add_threshold_le hm (hrec hC P hP)
    have hsum : ((I \ P.fixed).card : ℝ) + P.fixed.card = target M := by exact_mod_cast hcard'
    have hinde : ((I \ P.fixed).card : ℝ) ≤
        ((P.graph.induce ((P.live \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ) := by
      exact_mod_cast card_le_indepNum_induce hsurv hind
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, P, hP, ?_⟩
    change (10207 / 100000 : ℝ) * m M + (3 / 10000 : ℝ) * m M ≤ _
    linarith only [hneed, hsum, hinde]
  let tail := Real.exp (-(3 / 400000000 : ℝ) * m M)
  have hleaf (C : Finset ℕ) (hC : C ∈ 𝒞) (P : Leaf) (hP : P ∈ leaves C) :
      μ.real (bad P) ≤ tail := by
    obtain ⟨hChost, hCsize⟩ := hsize C hC
    have hPC := live_subset_of_mem_leavesT hP
    have hU := hPC.trans hChost
    obtain ⟨V, D, hpack, hbudget, _⟩ := hb hm hChost hCsize P hP
    have ha (sel) (hs : Selection P.graph P.live sel) :
        ∑ v ∈ P.live, marg P.live q sel v ≤ a :=
      marginal_sum_le_of_window hm hbudget
        (hwin hU hpack hs _ (window_width_bounds hm).1)
    have hUsize : (P.live.card : ℝ) ≤ 24 * m M :=
      (by exact_mod_cast card_le_card hPC : (P.live.card : ℝ) ≤ C.card).trans hCsize
    exact (indep_tail_of_marginals hU P.graph delta (t := t) ha (by dsimp [t]; positivity)
      (mul_pos (by norm_num) hm.sqrt_pos) hUsize).trans_eq (congrArg Real.exp (leaf_tail_exponent hm))
  have hper (C : Finset ℕ) (hC : C ∈ 𝒞) :
      μ.real (⋃ P ∈ leaves C, bad P) ≤ ((leaves C).card : ℝ) * tail := calc
    _ ≤ ∑ P ∈ leaves C, μ.real (bad P) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _P ∈ leaves C, tail := sum_le_sum (hleaf C hC)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have htotal : μ.real {ω | containsSidon (survivors M ω) (target M)} ≤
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
      exact sum_le_sum fun C' hC' => mul_le_mul_of_nonneg_right (by exact_mod_cast hmax C' hC') htail0
    _ = (𝒞.card : ℝ) * (((leaves C).card : ℝ) * tail) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (outerCost M) * (((leaves C).card : ℝ) * tail) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = Real.exp (outerCost M) * ((leaves C).card : ℝ) * tail := (mul_assoc ..).symm
    _ < _ := leaf_count_cost hm (hsize C hC).2 (hrec hC)

end

end ErdosSwarm.Erdos530Marginal
