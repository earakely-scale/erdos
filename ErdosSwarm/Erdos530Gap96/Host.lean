import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap.Assembly

/-!
# The host, the short event and step 7 of the 24/25 bound (briefs T2, T3, T5)

`Erdos530Gap96/PLAN.md`, briefs T2, T3 and T5: copies of `Erdos530Gap75.host75_bounds`,
`Erdos530Gap75.short_probability_75` and `Erdos530Gap75.visible_gap_75_of_large`
(`Erdos530Gap75/Assembly.lean`) with the numerals of the 24/25 plan: the deficit
`σ = 2/25`, the deletion probability `δ = 163/2000`, the slack `η = 10⁻⁹`, the host
`M = ⌊N/(1 − δ − η)⌋` (`host96`) and the range `N ≥ 2^1024`, so that `√M ≥ 2^512`.

The one new numerical fact is `(23/25)² < (24/25)²(1 − δ − η)`, that is
`0.8464 < 0.9216 · 0.918499999` (`(23/24)² < 1 − δ − η`).

Lean-checked. `visible_gap_96_of_large` is conditional on its hypothesis `hlarge` (the large
event has probability below `1/4`), which is the plan's T4 and is not proved here.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset MeasureTheory ErdosSwarm.Erdos530Gap

noncomputable section

set_option exponentiation.threshold 1024

/- ## The host `M = ⌊N/(1 − δ − η)⌋` and the short event -/

/-- **T2.** The floor uses `1 − δ − η`, and `(23/25)² < (1 − δ − η)(24/25)²`. The last bound
supplies the deviation for the accepted upper Hoeffding tail on the full host. A copy of
`Erdos530Gap75.host75_bounds`. -/
theorem host96_bounds (N : ℕ) (hN : 2 ^ 1024 ≤ N) :
    let M := host96 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 512 ≤ Real.sqrt M ∧
      (1 - sigma) * Real.sqrt M < (24 / 25 : ℝ) * Real.sqrt N ∧
      (delta : ℝ) * M + (eta / 2) * N ≤ (M : ℝ) - N := by
  let M := host96 N
  let keep : ℝ := 1 - (delta : ℝ) - eta
  have hu : 0 < keep := by norm_num [keep, delta, eta]
  have hN' : (2 : ℝ) ^ 1024 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have hfloor : (M : ℝ) ≤ N / keep := Nat.floor_le (by positivity)
  have hright : (N : ℝ) / keep < M + 1 := Nat.lt_floor_add_one _
  have hleft := (le_div_iff₀ hu).mp hfloor
  have hNM : N ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hu).mpr
    exact mul_le_of_le_one_right hN₀.le (by norm_num [keep, delta, eta])
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hMN : M ≤ 2 * N := by
    norm_num [keep, delta, eta] at hleft
    exact_mod_cast (show (M : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hN'.trans hNM'
  refine ⟨hNM, hMN, hm, ?_, ?_⟩
  · have hcoef : (1 - sigma) ^ 2 < (24 / 25 : ℝ) ^ 2 * keep := by
      norm_num [sigma, keep, delta, eta]
    have hM₀ := hN₀.trans_le hNM'
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [sigma]) (Real.sqrt_nonneg _))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₀.le, Real.sq_sqrt hN₀.le]
    calc _ < ((24 / 25 : ℝ) ^ 2 * keep) * M := mul_lt_mul_of_pos_right hcoef hM₀
         _ = (24 / 25 : ℝ) ^ 2 * (M * keep) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  · have hr := (div_lt_iff₀ hu).mp hright
    change (delta : ℝ) * M + eta / 2 * N ≤ (M : ℝ) - N
    norm_num [keep, delta, eta] at hr ⊢
    linarith only [hr, hNM', hN']

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- **T3.** The full-host upper tail works with excess `ηN/2` (accepted Hoeffding tail); a
copy of `Erdos530Gap75.short_probability_75` with `host96`. -/
theorem short_probability_96 (N : ℕ) (hN : 2 ^ 1024 ≤ N) :
    let M := host96 N
    (deletionLaw (host M) delta).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  let M := host96 N
  let Ω := host M
  obtain ⟨_, hM, _, _, hdiff⟩ := host96_bounds N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have hcap : (Ω.card : ℝ) ≤ 2 * N := by rw [hcard]; exact_mod_cast hM
  have hN' : (2 : ℝ) ^ 1024 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have htail := (bernoulli_card_hoeffding (Ω := Ω) (B := Ω) Subset.rfl delta hN₀
    (by norm_num [eta] : 0 < eta / 2) hcap).2
  have hsmall : Real.exp (-((eta / 2) ^ 2) * N) < 1 / 4 := by
    rw [neg_mul]
    apply exp_neg_lt_quarter
    norm_num [eta]
    linarith only [hN']
  refine (measureReal_mono (μ := deletionLaw Ω delta) ?_ (measure_ne_top _ _)).trans_lt
    (htail.trans_lt hsmall)
  intro ω hω
  let D := deleted Ω ω
  have hD : D ⊆ Ω := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.prop
  change (Ω \ D).card < N at hω
  change (delta : ℝ) * Ω.card + (eta / 2) * N ≤ ((D ∩ Ω).card : ℝ)
  rw [inter_eq_left.mpr hD, hcard]
  refine hdiff.trans ?_
  have hh := card_sdiff_add_card_eq_card hD
  have hs : M ≤ D.card + N := by omega
  have hs' : (M : ℝ) ≤ (D.card : ℝ) + N := by exact_mod_cast hs
  linarith

/- ## The target (step 7) -/

/-- **T5.** Step 7 of the plan: if a surviving host contains a Sidon set of `seedSize M σ`
elements with probability below `1/4`, then `ℓ(N) < (24/25)·√N`. A copy of
`Erdos530Gap75.visible_gap_75_of_large` with T2 and T3; holds for `N ≥ 2^1024`. -/
theorem visible_gap_96_of_large (N : ℕ) (hN : 2 ^ 1024 ≤ N)
    (hlarge : (deletionLaw (host (host96 N)) delta).real
      {ω | containsSidon (host (host96 N) \ deleted (host (host96 N)) ω)
        (seedSize (host96 N) sigma)} < 1 / 4) :
    (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N := by
  let Ω := host (host96 N)
  let μ := deletionLaw Ω delta
  let k := seedSize (host96 N) sigma
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) k}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge' : μ.real large < 1 / 4 := hlarge
  have hshort : μ.real short < 1 / 4 := short_probability_96 N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro he
    have hu := measureReal_union_le (μ := μ) large short
    rw [he, probReal_univ] at hu
    linarith only [hu, hlarge', hshort]
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hn : N ≤ (Ω \ deleted Ω ω).card := Nat.le_of_not_gt (fun h => hω (Or.inr h))
  have hbad : ¬ containsSidon (Ω \ deleted Ω ω) k := fun h => hω (Or.inl h)
  obtain ⟨_, hM, _, hc, _⟩ := host96_bounds N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors sdiff_subset hn hM hbad hc.le
  exact ell_lt_of_host hB h

end

end ErdosSwarm.Erdos530Gap96
