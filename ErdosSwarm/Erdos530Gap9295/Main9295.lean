import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap9295.TransferBudget
import ErdosSwarm.Erdos530Gap9295.LargeEvent
import ErdosSwarm.Erdos530Gap9295.Rows
import ErdosSwarm.Erdos530Gap9295.Width
import ErdosSwarm.Erdos530Gap9295.FirstLeafSize
import ErdosSwarm.Erdos530Gap9295.OuterCover
import ErdosSwarm.Erdos530Gap9295.Probability
import ErdosSwarm.Erdos530Gap9295.StretchRows
import ErdosSwarm.Erdos530Gap9295.ContinuousLower
import ErdosSwarm.Erdos530Gap93.Main93
import ErdosSwarm.Erdos530Gap93.FinalRules
import ErdosSwarm.Erdos530Gap93.IncidencePacking
import ErdosSwarm.Erdos530Gap93.GroupWindow
import ErdosSwarm.Erdos530Gap.Assembly
import ErdosSwarm.Erdos530Gap78.Assembly
import ErdosSwarm.Erdos530Limsup

/-!
# Assembly of the 0.9295 row of Erdős #530 from the edge rows

This is the finished part of `Plan.lean`'s assembly, moved into the library root, as
`Erdos530Gap93.Main93` did for the 93/100 row. The only open obligation of plan-9295 is
G1c″ `edge_rows : EdgeRows`, the replay of the edge certificates at `β = 2721/10000`. Every
other brief is proved in a root-imported module (see `PLAN.md`).

* G1c′ coverage (`base_rows_of_edges`): a local row does not depend on an interior image
  center `327 ≤ s ≤ n − 327` (`Erdos530Gap93.localRow_interior`), so the edge rows give every
  base row.
* `finite_width_of_edge_rows`: Lemma 7 (`width_of_bounds`) from the final rules, P4, G2, the
  group exclusion G2′, E1′, G3′–G5′ applied to the base rows, and W0′.
* H2 `host_bounds` and H3 `host_of_events`: the exact-size host of `N` points.
* `visible_gap_9295_of_edge_rows`: `EdgeRows → ∀ N ≥ 2^480, ℓ(N) < 0.929495·√N`. It combines
  C2 (`outer_cover` from C1), T2–T3 (`leaf_tail`), T4 (`large_event_of_count_rate` with T1)
  and H1 (`exact_size_mass`).
* `limsup_le_of_edge_rows` and `limsup_lt_of_edge_rows`: `limsup ℓ(N)/√N ≤ 0.929495 < 0.9295`
  through `Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap`.

`Plan.lean` keeps `edge_rows` as its only open obligation and closes `visible_gap_9295` with
`visible_gap_9295_of_edge_rows edge_rows`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory Filter ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (rowCost FinalRules IncidencePacking GroupWindow survivors)

noncomputable section

/-- G1c′ coverage, as in Gap93's `base_rows_of_edges`: the local row does not depend on an
image center `327 ≤ s ≤ n - 327` (`Erdos530Gap93.localRow_interior`). -/
theorem base_rows_of_edges (h : EdgeRows) : BaseRows := by
  intro a b hab hb hn h2 s hs
  by_cases he : s ≤ 327 ∨ a + b < s + 327
  · exact h a b hab hb hn h2 s hs he
  · simp only [not_or, not_le, not_lt] at he
    obtain ⟨c, hc, h1, h2⟩ := h a b hab hb hn h2 327 (by omega) (Or.inl le_rfl)
    refine ⟨c, ?_, h1, h2⟩
    unfold RowOK rowCost at hc ⊢
    rwa [Erdos530Gap93.localRow_interior he.1.le he.2]

/-- H2. Floor and coefficient inequalities for the exact-size host. -/
theorem host_bounds (N : ℕ) (hN : 2 ^ 480 ≤ N) :
    let M := host9295 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ coeff * Real.sqrt N := by
  let M := host9295 N
  have hq : 0 < q := by norm_num [q, delta]
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) (by norm_num [q, delta]))
  have hfloor : (M : ℝ) * q ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hN' : (2 : ℝ) ^ 480 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hN'.trans (by exact_mod_cast hNM)),
    ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ q by norm_num [q, delta])
        (Nat.cast_nonneg (α := ℝ) M)
    exact_mod_cast (show (M : ℝ) ≤ 2 * N by linarith only [hh, hfloor])
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num [kappa, gamma, q, delta]) (Real.sqrt_nonneg M))
      (by norm_num [coeff])).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N)]
    have hk : kappa ^ 2 ≤ coeff ^ 2 * q := by norm_num [kappa, gamma, q, delta, coeff]
    calc kappa ^ 2 * M ≤ (coeff ^ 2 * q) * M :=
           mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
         _ = coeff ^ 2 * (M * q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)

/-- H3. The strict comparison of the two events gives a host of exactly `N` points. -/
theorem host_of_events (N : ℕ) (hN : 2 ^ 480 ≤ N)
    (hbad : (deletionLaw (host (host9295 N)) delta).real
      {ω | containsSidon (survivors (host9295 N) ω) (target (host9295 N))} <
        1 / ((host9295 N : ℝ) + 1)) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < coeff * Real.sqrt N := by
  let M := host9295 N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad)
      ((exact_size_mass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, hMN, hk⟩ := host_bounds N hN
  exact trim_survivors (A := survivors M ω) sdiff_subset hcard.ge hMN habs (by simpa using hk)

/-- Lemma 7 from the edge rows: every other input is proved. -/
theorem finite_width_of_edge_rows (h : EdgeRows) : FiniteWidth :=
  width_of_bounds Erdos530Gap93.final_rules Erdos530Gap93.incidence_packing
    Erdos530Gap93.group_window group_exclusion transfer_budget
    (continuous_lower (stretch_rows (base_rows_of_edges h))) width_row

/-- The 0.929495 bound of Erdős #530 from `2^480`, given the edge rows (G1c″). -/
theorem visible_gap_9295_of_edge_rows (h : EdgeRows) :
    ∀ N : ℕ, 2 ^ 480 ≤ N → (Erdos530FC.ell N : ℝ) < coeff * Real.sqrt N := by
  intro N hN
  have ho : OuterCover :=
    outer_cover (first_leaf_size Erdos530Gap93.incidence_packing Erdos530Gap93.group_window)
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event_of_count_rate ho Erdos530Gap93.final_rules (finite_width_of_edge_rows h)
      (leaf_tail Erdos530Gap78.indepTail_holds) count_rate (host_bounds N hN).1)
  exact Erdos530Gap.ell_lt_of_host hB hs

/-- The limsup bound from the finite statement, given the edge rows. -/
theorem limsup_le_of_edge_rows (h : EdgeRows) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ coeff :=
  Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap (visible_gap_9295_of_edge_rows h)

/-- `limsup ℓ(N)/√N < 0.9295`, given the edge rows. -/
theorem limsup_lt_of_edge_rows (h : EdgeRows) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop < 9295 / 10000 :=
  (limsup_le_of_edge_rows h).trans_lt (by norm_num [coeff])

end

end ErdosSwarm.Erdos530Gap9295
