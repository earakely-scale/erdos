import ErdosSwarm.Erdos530Marginal.Lowering
import ErdosSwarm.Erdos530Marginal.Thin
import ErdosSwarm.Erdos530Marginal.GraphMean
import ErdosSwarm.Erdos530Marginal.MarginalWindow
import ErdosSwarm.Erdos530Marginal.BoundedDifferences
import ErdosSwarm.Erdos530Marginal.OuterCover
import ErdosSwarm.Erdos530Marginal.TerminalBudget
import ErdosSwarm.Erdos530Marginal.LargeEvent
import ErdosSwarm.Erdos530Marginal.Host
import ErdosSwarm.Erdos530Gap.Assembly
import ErdosSwarm.Erdos530Limsup

/-!
# The squared-marginal bound `ℓ(N) < (41/50)√N` from `2^1024` (Erdős #530)

This is the assembly of `Plan.lean`, moved into the library root so that `scripts/check.sh`
audits it. Every brief of `PLAN.md` is proved in a root-imported module:

* L1a `weighted_lowering` ([Lowering.lean](Lowering.lean)), L1b `weighted_graph_mean_of_lowering`
  ([GraphMean.lean](GraphMean.lean)), L1c `bern_thin` ([Thin.lean](Thin.lean)), L1d
  `threshold_bound_of_mean` ([ThresholdBound.lean](ThresholdBound.lean)) and L1
  `squared_marginals_of_threshold` ([SquaredMarginals.lean](SquaredMarginals.lean));
* L2 `marginal_window_of_sq` ([MarginalWindow.lean](MarginalWindow.lean));
* C `bounded_differences` ([BoundedDifferences.lean](BoundedDifferences.lean));
* K `outer_cover_of_host` ([OuterCover.lean](OuterCover.lean));
* B `terminal_budget` ([TerminalBudget.lean](TerminalBudget.lean));
* T4 `large_event_of_cover` ([LargeEvent.lean](LargeEvent.lean));
* H1 `exact_size_mass` ([Host.lean](Host.lean)).

This module wires them together (L1b → L1d → L1 → L2, then T4), proves the host lemmas H2
`host_bounds` and H3 `host_of_events` (with `trim_survivors'`, which drops the `M ≤ 2N` of
`Erdos530Gap.trim_survivors`), and exports

* `visible_gap_82 : ∀ N ≥ 2^1024, ℓ(N) < (41/50)√N`, and
* `limsup_le : limsup ℓ(N)/√N ≤ 41/50`, through `Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap`.

The separate namespace `ErdosSwarm.Erdos530Marginal.Main82` keeps these names apart from
`Plan.lean`, which imports the root and proves its statements from this module.
-/

namespace ErdosSwarm.Erdos530Marginal.Main82

open Filter Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

/- ## Lemma 1 and Lemma 2 wired from the briefs -/

/-- L1b. `E α_w(G_b) ≤ b² α_w(G) + b(1−b) w(U)`, from L1a. -/
theorem weighted_graph_mean (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bern U b (fun S => (alphaW G w S : ℝ)) ≤
      b ^ 2 * alphaW G w U + b * (1 - b) * ∑ v ∈ U, (w v : ℝ) :=
  weighted_graph_mean_of_lowering G w U hb0 hb1 fun T => weighted_lowering G w T

/-- L1d. `∑ w_v (p_v − u)₊ ≤ (1 − u/b)² α_w(G)` for `0 ≤ u ≤ b(1−b)`, from L1b and L1c. -/
theorem threshold_bound (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b u : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ b * (1 - b)) :
    ∑ v ∈ U, (w v : ℝ) * max (marg U b sel v - u) 0 ≤ (1 - u / b) ^ 2 * alphaW G w U :=
  threshold_bound_of_mean G w U hsel hb0 hb1 hu0 hu1
    (fun w' T _ ha0 ha1 => weighted_graph_mean G w' T ha0 ha1) fun _ _ f => bern_thin U f

/-- L1 (Lemma 1). `∑ w_v p_v² ≤ d(b) α_w(G)`, from L1d. -/
theorem squared_marginals (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) :
    ∑ v ∈ U, (w v : ℝ) * marg U b sel v ^ 2 ≤ dq b * alphaW G w U :=
  squared_marginals_of_threshold G w U hsel hb0 hb1 fun _ hu0 hu1 =>
    threshold_bound G w U hsel hb0 hb1 hu0 hu1

/-- L2 (Lemma 2), the marginal window (5), from L1 and L2a. -/
theorem marginal_window {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D : ℝ}
    {sel : Finset ℕ → Finset ℕ} {r : ℝ} (hM : 0 < M) (hU : U ⊆ host M)
    (hT : TerminalPacking M G U V D) (hsel : Selection G U sel) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : 0 < W) :
    (∑ v ∈ U, marg U r sel v) ^ 2 ≤
      dq r * (M + W) * (1 + (U.card + 2 * V + D) / W) :=
  marginal_window_of_sq hM hU hT hsel hr0 hr1 hW fun w =>
    squared_marginals G w U hsel hr0 hr1

/- ## The large event -/

/-- T4. The probability that a target of size `⌈k m⌉` survives is below `1/(M+1)`. -/
theorem large_event {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  apply large_event_of_cover hm (outer_cover_of_host hm) terminal_budget
  intro G U V D sel hU hpack hs W hW
  exact marginal_window (Nat.cast_pos.mp (Real.sqrt_pos.mp hm.sqrt_pos)) hU hpack hs
    (by norm_num [q, delta]) (by norm_num [q, delta]) hW

/- ## Host -/

theorem q_eq : q = 1 / 64 := by norm_num [q, delta]

/-- `M = 64 N`. -/
theorem hostM_eq (N : ℕ) : hostM N = 64 * N := by
  unfold hostM
  rw [q_eq, div_div_eq_mul_div, div_one, mul_comm]
  exact_mod_cast Nat.floor_natCast (64 * N)

/-- H2. Floor and coefficient inequalities for the exact-size host. -/
theorem host_bounds (N : ℕ) (hN : 2 ^ 1024 ≤ N) :
    let M := hostM N
    LargeHost M ∧ N ≤ M ∧ kappa * m M ≤ (41 / 50 : ℝ) * Real.sqrt N := by
  intro M
  have hM : (M : ℝ) = 64 * N := by simp [M, hostM_eq]
  have hN' : (2 : ℝ) ^ 1024 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le ?_, by simp [M, hostM_eq]; omega, ?_⟩
  · rw [← pow_mul, hM]
    have h64 : (N : ℝ) ≤ 64 * N := le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
    exact (le_of_eq (by norm_num)).trans (hN'.trans h64)
  · rw [m, hM, Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [kappa]) (Real.sqrt_nonneg _)

/-- `trim_survivors` without `M ≤ 2N` (the host here is `[1, 64N]`). -/
theorem trim_survivors' {M N : ℕ} {τ c : ℝ} {A : Finset ℕ} (hN : N ≤ A.card)
    (hbad : ¬ containsSidon A (seedSize M τ)) (hc : (1 - τ) * Real.sqrt M ≤ c) :
    ∃ B ⊆ A, B.card = N ∧ ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < c := by
  obtain ⟨B, hBA, hcard⟩ := exists_subset_card_eq hN
  refine ⟨B, hBA, hcard, ?_⟩
  intro S hSB hsid
  by_contra! h
  have hk : seedSize M τ ≤ S.card := Nat.ceil_le.mpr (hc.trans h)
  obtain ⟨T, hTS, hkT⟩ := exists_subset_card_eq hk
  exact hbad ⟨T, hTS.trans (hSB.trans hBA), Set.IsSidon.subset hsid hTS, hkT⟩

/-- H3. The strict comparison of the two events gives a host of exactly `N` points. -/
theorem host_of_events (N : ℕ) (hN : 2 ^ 1024 ≤ N)
    (hbad : (deletionLaw (host (hostM N)) delta).real
      {ω | containsSidon (survivors (hostM N) ω) (target (hostM N))} <
        1 / ((hostM N : ℝ) + 1)) :
    ∃ B : Finset ℕ, B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (41 / 50 : ℝ) * Real.sqrt N := by
  let M := hostM N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad)
      ((exact_size_mass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, _, hk⟩ := host_bounds N hN
  obtain ⟨B, -, hB, hs⟩ := trim_survivors' (A := survivors M ω) hcard.ge habs
    (by simpa using hk)
  exact ⟨B, hB, hs⟩

/- ## Exports -/

/-- **Erdős #530, squared-marginal row.** For every `N ≥ 2^1024`, `ℓ(N) < (41/50)√N`. -/
theorem visible_gap_82 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (41 / 50) * Real.sqrt N := by
  intro N hN
  obtain ⟨B, hB, hs⟩ := host_of_events N hN (large_event (host_bounds N hN).1)
  exact ell_lt_of_host hB hs

/-- The `41/50` upper bound for the limsup of `ℓ(N)/√N`. -/
theorem limsup_le :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 41 / 50 :=
  Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap visible_gap_82

end

end ErdosSwarm.Erdos530Marginal.Main82
