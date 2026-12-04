import ErdosSwarm.Erdos530Gap103.Assembly

/-!
# Stage-1 milestone of the 77/78 plan: `88/89` from a `K = 7` cover (brief A5)

This is the host part of `Erdos530Gap103.visible_gap_103_of_inputs` with the covering
coefficient `K = 35/4` replaced by `K = 7` (`upper-smaller-k2/NOTES.md`, Theorem 1 at
`R = 32`; `ErdosSwarm/Erdos530Gap78/PLAN.md`, "How the lemmas imply the target").

The cover itself (`cover_7_of_inputs`, brief A4) is not proved yet, so here it is an explicit
hypothesis `hcover`, stated exactly as the conclusion of `cover_7_of_inputs` in `Plan.lean`
(with `K` written out as `7`). Everything else is accepted: the canonical deletion theorem
`container_tail`, the estimate `Erdos530Gap103.entropy_and_error_103` (the same `gap`, `tail`,
`reserve`, `recordLog` and `refinementLog` as for 102/103), `bernoulli_card_hoeffding`,
`trim_survivors` and `ell_lt_of_host`.

Parameters: `δ = (τ + g)/(1 − 7τ) = 31263/781250` with `τ = 1/32`, `g = 13/10⁶`, so that
`(1 − 2δ) + δ(1 + 7τ) + g = 1 − τ` exactly; `η = 10⁻⁹`, `M = ⌊N/(1 − δ − η)⌋`, and
`(31/32)² < (1 − δ − η)(88/89)²` (≈ 0.938477 < 0.938532).

`Plan.lean` proves `visible_gap_89_of_inputs` by applying `visible_gap_89_of_cover` to
`cover_7_of_inputs`.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (tau gap tail reserve recordLog entropy_and_error_103)

noncomputable section

set_option exponentiation.threshold 1024

/-- The relative excess `η` allowed in the size of the surviving host (as for 102/103). -/
def eta89 : ℝ := 1 / 10 ^ 9
/-- `δ = (τ + g)/(1 − 7τ)`. -/
def delta89 : unitInterval := ⟨31263 / 781250, by constructor <;> norm_num⟩
/-- The expected surviving fraction of the host, less `η`. -/
def keep89 : ℝ := 1 - (delta89 : ℝ) - eta89
/-- The host size `M = ⌊N/(1 − δ − η)⌋`. -/
def host89 (N : ℕ) : ℕ := ⌊(N : ℝ) / keep89⌋₊

/-- The conclusion of `cover_7_of_inputs` (Theorem 1 of the note at `τ = 1/32`, `K = 7`). -/
def Cover7 : Prop :=
  ∀ {M : ℕ}, (2 : ℝ) ^ 240 ≤ Real.sqrt M →
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M tau + recordLog (Real.sqrt M)) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + 7 * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C

/-- The floor uses `keep89 = 1 − δ − η`. The last bound supplies the deviation for the
accepted upper Hoeffding tail on the full host. -/
theorem host89_bounds (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host89 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 360 ≤ Real.sqrt M ∧
      (1 - tau) * Real.sqrt M < (88 / 89 : ℝ) * Real.sqrt N ∧
      (delta89 : ℝ) * M + (eta89 / 2) * N ≤ (M : ℝ) - N := by
  let M := host89 N
  have hu : 0 < keep89 := by norm_num [keep89, delta89, eta89]
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have hfloor : (M : ℝ) ≤ N / keep89 := Nat.floor_le (by positivity)
  have hright : (N : ℝ) / keep89 < M + 1 := Nat.lt_floor_add_one _
  have hleft := (le_div_iff₀ hu).mp hfloor
  have hNM : N ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hu).mpr
    exact mul_le_of_le_one_right hN₀.le (by norm_num [keep89, delta89, eta89])
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hMN : M ≤ 2 * N := by
    norm_num [keep89, delta89, eta89] at hleft
    exact_mod_cast (show (M : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hN'.trans hNM'
  refine ⟨hNM, hMN, hm, ?_, ?_⟩
  · have hcoef : (1 - tau) ^ 2 < (88 / 89 : ℝ) ^ 2 * keep89 := by
      norm_num [tau, keep89, delta89, eta89]
    have hM₀ := hN₀.trans_le hNM'
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [tau]) (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₀.le, Real.sq_sqrt hN₀.le]
    calc _ < ((88 / 89 : ℝ) ^ 2 * keep89) * M := mul_lt_mul_of_pos_right hcoef hM₀
         _ = (88 / 89 : ℝ) ^ 2 * (M * keep89) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  · have hr := (div_lt_iff₀ hu).mp hright
    change (delta89 : ℝ) * M + eta89 / 2 * N ≤ (M : ℝ) - N
    norm_num [keep89, delta89, eta89] at hr ⊢
    linarith only [hr, hNM', hN']

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- Apply the accepted single-container deletion theorem `container_tail` to every member of
the `K = 7` cover and take a union. Here `(1 − 2δ) + δ(1 + 7τ) + g = 1 − τ` exactly. -/
theorem large_sidon_probability_89 (hcover : Cover7) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host89 N
    (deletionLaw (host M) delta89).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M tau)} < 1 / 4 := by
  let M := host89 N
  let m := Real.sqrt M
  let k := seedSize M tau
  obtain ⟨_, _, hm, _, _⟩ := host89_bounds N hN
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨herr, hbudget⟩ := entropy_and_error_103 hm
  obtain ⟨𝒞, hcount, hsize, hseed⟩ := hcover (le_trans (by norm_num) hm)
  let bad (C : Finset ℕ) : Set (Mask (host M)) :=
    {ω | containsSidon (C \ deleted (host M) ω) k}
  have hcov : {ω | containsSidon (host M \ deleted (host M) ω) k} ⊆ ⋃ C ∈ 𝒞, bad C := by
    rintro ω ⟨S, hS, hsid, hk⟩
    obtain ⟨C, hC, hSC⟩ := hseed S (hS.trans sdiff_subset) hsid hk.ge
    refine Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC, S, ?_, hsid, hk⟩⟩
    exact fun x hx => mem_sdiff.mpr ⟨hSC hx, (mem_sdiff.mp (hS hx)).2⟩
  have hprob (C) (hC : C ∈ 𝒞) :
      (deletionLaw (host M) delta89).real (bad C) ≤
        Real.exp (refinementLog m - tail ^ 2 * m) := by
    obtain ⟨hCM, hc⟩ := hsize C hC
    have hc' := hc.trans
      (mul_le_mul_of_nonneg_right (by norm_num [tau] : 1 + 7 * tau ≤ 2) hm₀)
    apply container_tail ⟨refinement_path, refinement_accounting⟩ exists_deletion_kernel
      (@bernoulli_card_hoeffding) hCM (le_trans (by norm_num) hm) hc'
      delta89 (by norm_num [delta89]) (by norm_num [tail])
    apply le_trans _ (Nat.le_ceil ((1 - tau) * m))
    have he := mul_le_mul_of_nonneg_right herr.le hm₀
    change (intervalError m + tail) * m ≤ gap * m at he
    change (1 - 2 * (delta89 : ℝ)) * m + (delta89 : ℝ) * C.card +
      (intervalError m + tail) * m ≤ (1 - tau) * m
    change (C.card : ℝ) ≤ (1 + 7 * tau) * m at hc
    norm_num [tau, delta89, gap] at hc he ⊢
    linarith only [hc, he]
  calc
    _ ≤ (𝒞.card : ℝ) * Real.exp (refinementLog m - tail ^ 2 * m) :=
      finite_union_bound _ _ bad _ _ hcov hprob
    _ ≤ Real.exp (coverLog M tau + recordLog m) * Real.exp (refinementLog m - tail ^ 2 * m) :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
    _ ≤ Real.exp (-(reserve * m)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change coverLog M tau + recordLog m + refinementLog m < (tail ^ 2 - reserve) * m at hbudget
      linarith only [hbudget]
    _ < _ := exp_neg_lt_quarter (by norm_num [reserve]; linarith only [hm])

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- The full-host upper tail works with excess `ηN/2` (accepted Hoeffding tail). -/
theorem short_probability_89 (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host89 N
    (deletionLaw (host M) delta89).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  let M := host89 N
  let Ω := host M
  obtain ⟨_, hM, _, _, hdiff⟩ := host89_bounds N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have hcap : (Ω.card : ℝ) ≤ 2 * N := by rw [hcard]; exact_mod_cast hM
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have htail := (bernoulli_card_hoeffding (Ω := Ω) (B := Ω) Subset.rfl delta89 hN₀
    (by norm_num [eta89] : 0 < eta89 / 2) hcap).2
  have hsmall : Real.exp (-((eta89 / 2) ^ 2) * N) < 1 / 4 := by
    rw [neg_mul]
    apply exp_neg_lt_quarter
    norm_num [eta89]
    linarith only [hN']
  refine (measureReal_mono (μ := deletionLaw Ω delta89) ?_ (measure_ne_top _ _)).trans_lt
    (htail.trans_lt hsmall)
  intro ω hω
  let D := deleted Ω ω
  have hD : D ⊆ Ω := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.prop
  change (Ω \ D).card < N at hω
  change (delta89 : ℝ) * Ω.card + (eta89 / 2) * N ≤ ((D ∩ Ω).card : ℝ)
  rw [inter_eq_left.mpr hD, hcard]
  refine hdiff.trans ?_
  have hh := card_sdiff_add_card_eq_card hD
  have hs : M ≤ D.card + N := by omega
  have hs' : (M : ℝ) ≤ (D.card : ℝ) + N := by exact_mod_cast hs
  linarith

/-- **Brief A5, host part.** A `K = 7` cover (the conclusion of `cover_7_of_inputs`) gives
`ℓ(N) < (88/89)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_89_of_cover (hcover : Cover7) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (88 / 89) * Real.sqrt N := by
  let Ω := host (host89 N)
  let μ := deletionLaw Ω delta89
  let k := seedSize (host89 N) tau
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) k}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge : μ.real large < 1/4 := large_sidon_probability_89 hcover N hN
  have hshort : μ.real short < 1/4 := short_probability_89 N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro he
    have hu := measureReal_union_le (μ := μ) large short
    rw [he, probReal_univ] at hu
    linarith only [hu, hlarge, hshort]
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hn : N ≤ (Ω \ deleted Ω ω).card := Nat.le_of_not_gt (fun h => hω (Or.inr h))
  have hbad : ¬ containsSidon (Ω \ deleted Ω ω) k := fun h => hω (Or.inl h)
  obtain ⟨_, hM, _, hc, _⟩ := host89_bounds N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors sdiff_subset hn hM hbad hc.le
  exact ell_lt_of_host hB h

end

end ErdosSwarm.Erdos530Gap78
