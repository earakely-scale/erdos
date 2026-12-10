import ErdosSwarm.Erdos530Gap94.OuterCover
import ErdosSwarm.Erdos530Gap94.AlphaUpper
import ErdosSwarm.Erdos530Gap96.Large

/-!
# The large event of the 47/50 plan for Erdős #530

Brief T4 of `PLAN.md`: a union bound over the outer cover (C2) and the final leaves at
`lastLevel M = ⌈3 w^2 / 2⌉`. The model is `Erdos530Gap96.large_sidon_probability_96_of_width`.
At density `r = 12 / w^2` the accepted record theorems give `|F| ≤ r |C| ≤ recFrac · m`
for a container of size at most `4 m`, and `log #leaves ≤ r |C| (1 - log r) ≤ finalCost`.
A leaf with `α < (κ - recFrac) m` contributes nothing: an induced subgraph on a subset has
no larger independence number. Every other leaf is width-bounded (W6, `FiniteWidth`), so
the leaf tail (T3, `LeafTail`) bounds it by `exp (-rate m)`. The count margin T1
(`count_rate`, moved here unchanged from `Plan.lean`) makes the total below `1 / (M + 1)`.
`FiniteWidth` also moves here unchanged.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (leaves)
open ErdosSwarm.Erdos530Gap78 (card_le_indepNum_induce)
open scoped Classical

noncomputable section

def FiniteWidth : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), (kappa - recFrac M) * m M ≤ alpha P →
      (alpha P : ℝ) + (delta : ℝ) * ((P.live.card : ℝ) - alpha P) < (1 + eta) * m M

/-- T1. The entropy budget includes the price of conditioning on exactly N survivors. -/
theorem count_rate {M : ℕ} (hm : LargeHost M) :
    outerCost M + finalCost M + Real.log ((M : ℝ) + 1) < rate * m M := by
  let t : ℝ := 2 ^ 14
  let z := w M / t
  let K : ℝ := 224 * (7 / 10)
  obtain ⟨htw, hw16⟩ := scale_facts hm
  have ht : 0 < t := by norm_num [t]
  have hz : 1 ≤ z := (one_le_div ht).mpr htw
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hw : w M = t * z := by dsimp [z]; field_simp
  have hlog₂ : Real.log 2 ≤ 7 / 10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlog : Real.log (m M) ≤ K * z := by
    rw [← hw16, Real.log_pow, hw, Real.log_mul ht.ne' hz₀.ne', show t = (2 : ℝ) ^ 14 from rfl,
      Real.log_pow]
    dsimp [K]
    linarith only [hlog₂, Real.log_le_sub_one_of_pos hz₀, hz]
  have hlogM : Real.log M ≤ 2 * K * z := by
    rw [m, Real.log_sqrt (Nat.cast_nonneg M)] at hlog
    calc Real.log M = 2 * (Real.log M / 2) := by ring
         _ ≤ 2 * (K * z) := mul_le_mul_of_nonneg_left hlog (by norm_num)
         _ = _ := by ring
  have hM : (2 : ℝ) ≤ M := by
    have hm' : (2 : ℝ) ≤ m M := (by norm_num : (2 : ℝ) ≤ 2 ^ 224).trans hm
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm' 2
    rw [Real.sq_sqrt (Nat.cast_nonneg M)] at hs
    linarith
  have hmode : Real.log ((M : ℝ) + 1) ≤ 2 * Real.log M := by
    have hh : (M : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by nlinarith only [hM, sq_nonneg ((M : ℝ) - 2)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hh
  have hmodeCount : outerCost M + finalCost M + Real.log ((M : ℝ) + 1) ≤
      w M ^ 14 * (122 + 105 / 4 * Real.log (m M)) +
        (4 + 4 * w M ^ 4 * Real.log M) * Real.log M := by
    refine (add_le_add (le_refl (outerCost M + finalCost M)) hmode).trans_eq ?_
    unfold outerCost firstCost finalCost recFrac
    rw [← hw16]
    have hw₀ : w M ≠ 0 := (ht.trans_le htw).ne'
    field_simp
    ring
  have hK : 0 ≤ K := by norm_num [K]
  have ht₀ : 0 ≤ t := ht.le
  have hbig :
      122 * t ^ 14 + (105 / 4 * K * t ^ 14) + 8 * K + 16 * t ^ 4 * K ^ 2 < rate * t ^ 16 := by
    norm_num [t, K, rate]
  calc
    _ ≤ _ := hmodeCount
    _ ≤ (t * z) ^ 14 * (122 + 105 / 4 * (K * z)) +
        (4 + 4 * (t * z) ^ 4 * (2 * K * z)) * (2 * K * z) := by
        rw [hw]
        gcongr
    _ = 122 * t ^ 14 * z ^ 14 + (105 / 4 * K * t ^ 14) * z ^ 15 +
          (8 * K) * z ^ 1 + (16 * t ^ 4 * K ^ 2) * z ^ 6 := by ring
    _ ≤ 122 * t ^ 14 * z ^ 16 + (105 / 4 * K * t ^ 14) * z ^ 16 +
          (8 * K) * z ^ 16 + (16 * t ^ 4 * K ^ 2) * z ^ 16 := by
        gcongr <;> norm_num
    _ = (122 * t ^ 14 + (105 / 4 * K * t ^ 14) + 8 * K + 16 * t ^ 4 * K ^ 2) * z ^ 16 := by ring
    _ < (rate * t ^ 16) * z ^ 16 := mul_lt_mul_of_pos_right hbig (pow_pos hz₀ _)
    _ = rate * m M := by rw [← hw16, hw, mul_pow]; ring

/-- Density `12 / w^2` at the last level: `3 ≤ lastLevel M`, `18 ≤ r · lastLevel M`, and the
fraction is in `(0, 1]`. -/
theorem last_level_density {M : ℕ} (hm : LargeHost M) :
    3 ≤ lastLevel M ∧ 0 < 12 / w M ^ 2 ∧ 12 / w M ^ 2 ≤ 1 ∧
      18 ≤ (12 / w M ^ 2) * lastLevel M := by
  obtain ⟨hw, _⟩ := scale_facts hm
  have hw0 : 0 < w M := lt_of_lt_of_le (by norm_num) hw
  have hu0 : 0 < w M ^ 2 := by positivity
  have hu : (12 : ℝ) ≤ w M ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 2)
  have hceil : 3 * w M ^ 2 / 2 ≤ (lastLevel M : ℝ) := Nat.le_ceil _
  have hl : 3 ≤ lastLevel M := by
    exact_mod_cast (show (3 : ℝ) ≤ lastLevel M by linarith)
  have hr : 0 < 12 / w M ^ 2 := by positivity
  refine ⟨hl, hr, (div_le_one hu0).mpr hu, ?_⟩
  calc (18 : ℝ) = (12 / w M ^ 2) * (3 * w M ^ 2 / 2) := by field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hceil hr.le

/-- At the last level, a container of size at most `4 m` has at most `exp (finalCost M)`
leaves. -/
theorem final_leaf_count {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ 4 * m M) :
    ((leaves C (lastLevel M)).card : ℝ) ≤ Real.exp (finalCost M) := by
  obtain ⟨hl, hr, hr1, h18⟩ := last_level_density hm
  obtain ⟨hw, hw16⟩ := scale_facts hm
  have hw0 : 0 < w M := lt_of_lt_of_le (by norm_num) hw
  have hu0 : 0 < w M ^ 2 := by positivity
  refine (Erdos530Gap103.leaf_count_of_level C hl hr hr1 h18).trans ?_
  apply Real.exp_le_exp.mpr
  have e1 : Real.log (12 / w M ^ 2) = Real.log 12 - 2 * Real.log (w M) := by
    rw [Real.log_div (by norm_num) hu0.ne', Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (m M) = 16 * Real.log (w M) := by
    rw [← hw16, Real.log_pow]
    push_cast
    ring
  have e3 : recFrac M * m M = (12 / w M ^ 2) * (4 * m M) := by
    rw [recFrac]
    field_simp
    ring
  have hlog : Real.log (12 / w M ^ 2) ≤ 0 := Real.log_nonpos hr.le hr1
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  rw [finalCost, e3, e2]
  calc (12 / w M ^ 2) * C.card * (1 - Real.log (12 / w M ^ 2))
      ≤ (12 / w M ^ 2) * (4 * m M) * (1 - Real.log (12 / w M ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hr.le) (by linarith)
    _ ≤ (12 / w M ^ 2) * (4 * m M) * (1 + 16 * Real.log (w M) / 8) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [e1]
        linarith

/-- At the last level, the run on a Sidon target in a container of size at most `4 m`
records at most `recFrac · m` points. -/
theorem final_fixed_card {M : ℕ} (hm : LargeHost M) {C I : Finset ℕ}
    (hC : (C.card : ℝ) ≤ 4 * m M) (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    ((follow C (lastLevel M) I).1.fixed.card : ℝ) ≤ recFrac M * m M := by
  obtain ⟨hl, hr, _, h18⟩ := last_level_density hm
  obtain ⟨hw, _⟩ := scale_facts hm
  have hw0 : 0 < w M := lt_of_lt_of_le (by norm_num) hw
  calc _ ≤ (12 / w M ^ 2) * C.card := Erdos530Gap103.fixed_card_le_of_level hl h18 hI hs
    _ ≤ (12 / w M ^ 2) * (4 * m M) := mul_le_mul_of_nonneg_left hC hr.le
    _ = recFrac M * m M := by rw [recFrac]; field_simp; ring

/-- The outer threshold is below the target size, since `4/5 < κ`. -/
theorem outerSize_le_target (M : ℕ) : outerSize M ≤ target M := by
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  norm_num [kappa, q, delta]

/-- T4. Union bound over the outer cover and the final leaves. An unretained
leaf cannot contribute an independent set of the required size. -/
theorem large_event (_ho : OuterCover) (_hw : FiniteWidth) (_ht : LeafTail)
    (_hc : type_of% @count_rate) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  obtain ⟨𝒞, hcountC, hsizeC, hcoverC⟩ := _ho _hm
  set k := target M with hkdef
  set t : ℝ := (kappa - recFrac M) * m M with htdef
  have hl3 := (last_level_density _hm).1
  let Ω := host M
  let μ := deletionLaw Ω delta
  let bad (L : Leaf) : Set (Mask Ω) :=
    {ω | t ≤ ((L.graph.induce ((L.live \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  have hk : kappa * m M ≤ (k : ℝ) := by
    have h : (1 - (1 - kappa)) * m M ≤ (k : ℝ) := Nat.le_ceil _
    rwa [sub_sub_cancel] at h
  -- A surviving Sidon set of size `k` lies in some leaf's tail event.
  have hcov : {ω | containsSidon (survivors M ω) k} ⊆
      ⋃ C ∈ 𝒞, ⋃ L ∈ leaves C (lastLevel M), bad L := by
    rintro ω ⟨S, hS, hsid, hSk⟩
    have hSh : S ⊆ host M := hS.trans sdiff_subset
    obtain ⟨C, hC, hSC⟩ := hcoverC S hSh hsid (hSk ▸ outerSize_le_target M)
    obtain ⟨_, _, hfol, _, _, _⟩ := refinement_path C S (lastLevel M) hl3 hSC hsid
    have hfix := final_fixed_card _hm (hsizeC C hC).2 hSC hsid
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, _, mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hSC, hsid⟩, rfl⟩, ?_⟩
    set L := (follow C (lastLevel M) S).1.leaf
    let J := S ∩ L.live
    have hJ : J ⊆ L.live \ deleted Ω ω := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (hS (mem_inter.mp hx).1)).2⟩
    have hle := card_le_indepNum_induce hJ hfol.2
    have hSJ : S.card ≤ L.fixed.card + J.card := by
      calc S.card ≤ (L.fixed ∪ J).card := card_le_card (fun x hx => by
              rcases mem_union.mp (hfol.1 hx) with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩))
        _ ≤ _ := card_union_le _ _
    have h1 : (k : ℝ) ≤ L.fixed.card + J.card := by rw [← hSk]; exact_mod_cast hSJ
    have h2 : (J.card : ℝ) ≤
        ((L.graph.induce ((L.live \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ) := by
      exact_mod_cast hle
    have h3 : (L.fixed.card : ℝ) ≤ recFrac M * m M := hfix
    show t ≤ _
    rw [htdef]
    linarith
  -- Each leaf's tail, times the total count, is below `1 / (M + 1)`.
  set E := Real.exp (outerCost M + finalCost M) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have htarget : E * Real.exp (-rate * m M) < 1 / ((M : ℝ) + 1) := by
    rw [hEdef, ← Real.exp_add, one_div, ← Real.exp_log hM1, ← Real.exp_neg]
    apply Real.exp_lt_exp.mpr
    linarith [_hc _hm]
  have hbad (C : Finset ℕ) (hC : C ∈ 𝒞) (L : Leaf) (hL : L ∈ leaves C (lastLevel M)) :
      E * μ.real (bad L) < 1 / ((M : ℝ) + 1) := by
    have hL' := hL
    simp only [leaves, mem_image, mem_filter, mem_powerset] at hL'
    obtain ⟨I, ⟨hIC, hIsid⟩, rfl⟩ := hL'
    obtain ⟨_, _, _, hsub, _, _⟩ := refinement_path C I (lastLevel M) hl3 hIC hIsid
    set s := (follow C (lastLevel M) I).1
    have hUC : s.live ⊆ C := fun x hx => hsub (mem_union_right _ hx)
    have hUhost : s.live ⊆ host M := hUC.trans (hsizeC C hC).1
    by_cases hαt : t ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ)
    · have hwid := _hw _hm (hsizeC C hC).1 (hsizeC C hC).2 s.leaf hL hαt
      have htl := _ht _hm (U := s.live) hUhost s.leaf.graph hwid.le
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htl hE.le) htarget
    · have hempty : bad s.leaf = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, bad]
        have hmono := Erdos530Gap96.indepNum_induce_le_of_subset s.leaf.graph
          (sdiff_subset : s.live \ deleted Ω ω ⊆ s.live)
        have hmono' : ((s.leaf.graph.induce ((s.live \ deleted Ω ω : Finset ℕ) :
            Set ℕ)).indepNum : ℝ) ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ) := by
          exact_mod_cast hmono
        exact lt_of_le_of_lt hmono' (not_le.mp hαt)
      rw [hempty, measureReal_empty, mul_zero]
      positivity
  -- The union bound.
  let c : ℝ := 1 / ((M : ℝ) + 1) / E
  have hc0 : 0 ≤ c := by positivity
  have hbc (C : Finset ℕ) (hC : C ∈ 𝒞) (L : Leaf) (hL : L ∈ leaves C (lastLevel M)) :
      μ.real (bad L) < c := by
    rw [lt_div_iff₀ hE, mul_comm]
    exact hbad C hC L hL
  have hsum : ∑ C ∈ 𝒞, ∑ L ∈ leaves C (lastLevel M), μ.real (bad L) < 1 / ((M : ℝ) + 1) := by
    by_cases hne : ∃ C ∈ 𝒞, (leaves C (lastLevel M)).Nonempty
    · calc
        _ < ∑ C ∈ 𝒞, ∑ _L ∈ leaves C (lastLevel M), c := by
          obtain ⟨C₀, hC₀, hL₀⟩ := hne
          exact sum_lt_sum (fun C hC => sum_le_sum fun L hL => (hbc C hC L hL).le)
            ⟨C₀, hC₀, sum_lt_sum_of_nonempty hL₀ fun L hL => hbc C₀ hC₀ L hL⟩
        _ = ∑ C ∈ 𝒞, ((leaves C (lastLevel M)).card : ℝ) * c := by
          simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ _C ∈ 𝒞, Real.exp (finalCost M) * c :=
          sum_le_sum fun C hC =>
            mul_le_mul_of_nonneg_right (final_leaf_count _hm (hsizeC C hC).2) hc0
        _ = (𝒞.card : ℝ) * (Real.exp (finalCost M) * c) := by
          simp [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (outerCost M) * (Real.exp (finalCost M) * c) :=
          mul_le_mul_of_nonneg_right hcountC (by positivity)
        _ = 1 / ((M : ℝ) + 1) := by
          have : E = Real.exp (outerCost M) * Real.exp (finalCost M) := by
            rw [hEdef, ← Real.exp_add]
          simp only [c]
          rw [this]
          field_simp
    · simp only [not_exists, not_and, not_nonempty_iff_eq_empty] at hne
      have h0 : ∑ C ∈ 𝒞, ∑ L ∈ leaves C (lastLevel M), μ.real (bad L) = 0 :=
        sum_eq_zero fun C hC => by rw [hne C hC]; simp
      rw [h0]
      positivity
  calc
    _ ≤ μ.real (⋃ C ∈ 𝒞, ⋃ L ∈ leaves C (lastLevel M), bad L) :=
      measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ C ∈ 𝒞, μ.real (⋃ L ∈ leaves C (lastLevel M), bad L) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ C ∈ 𝒞, ∑ L ∈ leaves C (lastLevel M), μ.real (bad L) :=
      sum_le_sum fun C _ => measureReal_biUnion_finset_le _ _
    _ < 1 / ((M : ℝ) + 1) := hsum

end

end ErdosSwarm.Erdos530Gap94
