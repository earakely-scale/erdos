import ErdosSwarm.Erdos530Marginal.HostK
import ErdosSwarm.Erdos530Marginal.LargeEventK
import ErdosSwarm.Erdos530Marginal.TerminalBudgetA
import ErdosSwarm.Erdos530Marginal.OuterCoverK
import ErdosSwarm.Erdos530Marginal.LimsupQ
import ErdosSwarm.Erdos530Marginal.Main82

/-!
# `limsup ℓ(N)/√N ≤ √(2/3)` (Erdős #530, S5)

S5 of the split (38234) of t-460c5d2fe7. `Main82.lean` runs the squared-marginal chain at one
fixed retention `q = 1/64`. Here the retention `1/K` is a parameter, so the chain gives
`ℓ(N) < c √N` eventually for every `c > √(K · dq (1/K)) = √((2 + 1/K³)/3)`. Letting `K → ∞`
gives the limsup `√(2/3)`.

Inputs (all root-imported):
* S1 `HostK.exact_size_massK`, `HostK.kappa_sqrt_le`: the exact-size host `K·N` at retention
  `1/K` ([HostK.lean](HostK.lean));
* S2 `OuterCoverK.outer_cover_eventually`, `OuterCoverK.outerCost_div_sqrt_tendsto`: the outer
  cover at target density `κ`, here with seed density `σ = κ/2` and cap `A = σ + 1 + 3/σ`
  ([OuterCoverK.lean](OuterCoverK.lean));
* S3 `terminal_budget_eventually`, `leaf_count_eventually`, `tendsto_record_rate`
  ([TerminalBudgetA.lean](TerminalBudgetA.lean));
* S4 `LargeEventK.large_event_K` ([LargeEventK.lean](LargeEventK.lean));
* S0 `limsup_le_of_forall_gt`, `exists_K_of_gt` ([LimsupQ.lean](LimsupQ.lean));
* `Main82.trim_survivors'` and `ell_lt_of_host` for the host step.

Exports:
* `ell_lt_of_large_event`: the host step, from the large event at any density `κ ≤ c/√K`;
* `eventually_ell_lt : 2 ≤ K → √((2 + 1/K³)/3) < c → ∀ᶠ N, ℓ(N) < c √N`;
* `limsup_le_sqrt_two_thirds : limsup ℓ(N)/√N ≤ √(2/3)`.
-/

namespace ErdosSwarm.Erdos530Marginal.MainTwoThirds

open Filter Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap94 (Cover outerCost)
open scoped Classical Topology

noncomputable section

/-- `dq (1/K) = ((2 + 1/K³)/3) / K`. -/
theorem dq_one_div {K : ℝ} (hK : 0 < K) : dq (1 / K) = ((2 + 1 / K ^ 3) / 3) / K := by
  unfold dq
  field_simp

/-- The host step at retention `1/K`: if a surviving Sidon set of size `⌈κ√M⌉` has probability
below `1/(M + 1)` eventually and `κ√K ≤ c`, then `ℓ(N) < c √N` eventually. -/
theorem ell_lt_of_large_event {K : ℕ} (hKpos : 0 < K) {c κ : ℝ} (hc0 : 0 ≤ c) (hκ0 : 0 ≤ κ)
    (hκc : κ ^ 2 * K ≤ c ^ 2)
    (hevent : ∀ᶠ M : ℕ in atTop, (deletionLaw (host M) (HostK.deltaK K)).real
      {ω | containsSidon (survivors M ω) (seedSize M (1 - κ))} < 1 / ((M : ℝ) + 1)) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N := by
  have hKN : Tendsto (fun N : ℕ => K * N) atTop atTop :=
    tendsto_id.const_mul_atTop' hKpos
  filter_upwards [hKN.eventually hevent] with N hN
  have hmass := HostK.exact_size_massK hKpos N
  have hex : ∃ ω, (survivors (K * N) ω).card = N ∧
      ¬ containsSidon (survivors (K * N) ω) (seedSize (K * N) (1 - κ)) := by
    by_contra! h
    have hsub : {ω | (survivors (K * N) ω).card = N} ⊆
        {ω | containsSidon (survivors (K * N) ω) (seedSize (K * N) (1 - κ))} :=
      fun _ hω => h _ hω
    exact (not_le_of_gt hN) (hmass.trans (measureReal_mono hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨B, -, hB, hsB⟩ := Main82.trim_survivors' (A := survivors (K * N) ω)
    (c := c * Real.sqrt N) hcard.ge habs (by
      rw [sub_sub_cancel]
      simpa [Nat.cast_mul] using HostK.kappa_sqrt_le K N hκ0 hc0 hκc)
  exact ell_lt_of_host hB hsB

/-- Eventually `ℓ(N) < c √N` at retention `1/K`, for every `c > √((2 + 1/K³)/3)`. -/
theorem eventually_ell_lt {K : ℕ} (hK : 2 ≤ K) {c : ℝ}
    (hc : Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3) < c) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N := by
  have hKpos : 0 < K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  set d := Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hc0 : 0 < c := hd0.trans_lt hc
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  set κ := c / Real.sqrt K with hκ
  have hκ0 : 0 < κ := div_pos hc0 hsK
  set e := d / Real.sqrt K with he
  have he0 : 0 ≤ e := div_nonneg hd0 hsK.le
  have hdq : Real.sqrt (dq (1 / (K : ℝ))) = e := by
    rw [dq_one_div hK0, Real.sqrt_div' _ hK0.le]
  set s := κ - e with hs
  have hs0 : 0 < s := by
    rw [hs, hκ, he, sub_pos]
    exact div_lt_div_of_pos_right hc hsK
  set ε := s / (3 * (e + 1)) with hε
  set g := s / 3 with hg
  have hε0 : 0 < ε := by positivity
  have hg0 : 0 < g := by positivity
  have hgap : (1 + ε) * Real.sqrt (dq (1 / (K : ℝ))) + g < κ := by
    rw [hdq]
    have h1 : ε * e ≤ s / 3 := by
      rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : κ = e + s := by rw [hs]; ring
    nlinarith
  set σ := κ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσκ : σ < κ := by rw [hσ]; linarith
  set A := σ + 1 + 3 / σ with hA
  have hA0 : 0 < A := by positivity
  have hAm : 2 < σ * (A - σ - 1) := by
    have : σ * (A - σ - 1) = 3 := by
      rw [hA]
      field_simp
      ring
    linarith
  have hevent := LargeEventK.large_event_K hK1 (HostK.deltaK K) (HostK.one_sub_deltaK K)
    hA0 hε0 hg0 hgap (tendsto_record_rate A) (OuterCoverK.outer_cover_eventually hσ0 hσκ hAm)
    (terminal_budget_eventually hA0 hε0)
    (leaf_count_eventually hA0 (by positivity : 0 < 2 * g ^ 2 / A)
      OuterCoverK.outerCost_div_sqrt_tendsto)
  have hκc : κ ^ 2 * K ≤ c ^ 2 := by
    rw [hκ, div_pow, Real.sq_sqrt hK0.le, div_mul_cancel₀ _ hK0.ne']
  exact ell_lt_of_large_event hKpos hc0.le hκ0.le hκc hevent

/-- **Erdős #530.** `limsup ℓ(N)/√N ≤ √(2/3)`. -/
theorem limsup_le_sqrt_two_thirds :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ Real.sqrt (2 / 3) :=
  limsup_le_of_forall_gt fun _ hc => by
    obtain ⟨K, hK, hKc⟩ := exists_K_of_gt hc
    exact eventually_atTop.mp (eventually_ell_lt (by omega) hKc)

end

end ErdosSwarm.Erdos530Marginal.MainTwoThirds
