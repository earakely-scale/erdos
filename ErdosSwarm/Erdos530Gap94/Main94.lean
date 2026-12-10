import ErdosSwarm.Erdos530Gap96.Main96
import ErdosSwarm.Erdos530Gap94.Census
import ErdosSwarm.Erdos530Gap94.ContinuousLower
import ErdosSwarm.Erdos530Gap94.AlphaUpper
import ErdosSwarm.Erdos530Gap94.GridRows
import ErdosSwarm.Erdos530Gap94.StretchRows
import ErdosSwarm.Erdos530Gap94.GridSound
import ErdosSwarm.Erdos530Gap94.GridBase
import ErdosSwarm.Erdos530Gap94.LargeEvent
import ErdosSwarm.Erdos530Gap94.LocalReps
import ErdosSwarm.Erdos530Gap94.OuterCover
import ErdosSwarm.Erdos530Gap94.OuterLeafSize
import ErdosSwarm.Erdos530Gap94.PackedUpper
import ErdosSwarm.Erdos530Gap94.ScaledLower
import ErdosSwarm.Erdos530Gap94.SeedFacts
import ErdosSwarm.Erdos530Gap94.GraphRecords
import ErdosSwarm.Erdos530Gap94.FirstCover
import ErdosSwarm.Erdos530Gap94.Probability
import ErdosSwarm.Erdos530Gap94.Transfer
import ErdosSwarm.Erdos530Gap94.Width

/-!
# The 47/50 upper bound for Erdős #530 at `N ≥ 2^448`

The paper proof is `experiments/erdos530/upper-slope/NOTES.md` (finite row, §§1–5), with
`experiments/erdos530/paper/slope.tex`. `PLAN.md` maps each brief of the plan to the
imported module that proves it. This module holds the last four theorems of the former
`Plan.lean` (at 47e581f), with their statements unchanged:

* F1 `scaled_records`, from the accepted level-generic `fixed_card_le_of_level` and
  `leaf_count_of_level`;
* H2 `host_bounds` and H3 `host_of_events`, the exact-size host from H1 (`exact_size_mass`);
* the target `visible_gap_94 : ∀ N, 2 ^ 448 ≤ N → ℓ(N) < (47/50)·√N`, which assembles C2
  (`outer_cover_of_parts`), G1–G5 (`base_rows`, `stretch_rows`, `continuous_lower`), W6
  (`width_of_bounds`), T3 (`leaf_tail`), T4 (`large_event`) and H1–H3, and finishes with
  `ell_lt_of_host`.

The root check is `experiments/erdos530/plan-94/CheckMain94.lean`.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves isoR)
open ErdosSwarm.Erdos530Gap96 (progCount tent)
open scoped Classical

noncomputable section

/- ## Five-rule leaves and packing with the partner map retained -/

/-- F1. This choice of level gives the paper's entropy budget using the
accepted factor 18 in the two level-generic record theorems. -/
theorem scaled_records {u : ℝ} (hu : 12 ≤ u) (C I : Finset ℕ)
    (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    ((follow C (level u) I).1.fixed.card : ℝ) ≤ (12 / u) * C.card ∧
      ((leaves C (level u)).card : ℝ) ≤
        Real.exp ((12 / u) * C.card * (1 - Real.log (12 / u))) := by
  have hu0 : 0 < u := by linarith
  have hceil : 3 * u / 2 ≤ (level u : ℝ) := Nat.le_ceil _
  have hl : 3 ≤ level u := by exact_mod_cast (show (3 : ℝ) ≤ level u by linarith)
  have hr : 0 < 12 / u := by positivity
  have hr1 : 12 / u ≤ 1 := (div_le_one hu0).mpr hu
  have h18 : 18 ≤ (12 / u) * level u := by
    calc (18 : ℝ) = (12 / u) * (3 * u / 2) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hceil hr.le
  exact ⟨Erdos530Gap103.fixed_card_le_of_level hl h18 hI hs,
    Erdos530Gap103.leaf_count_of_level C hl hr hr1 h18⟩

-- `loss` and `MappedPacking` are in Data.lean; P1 `mapped_packing` is in PackedUpper.lean.

-- `OuterLeafSize`, `OuterCover` and C2 `outer_cover_of_parts` are in OuterCover.lean.
-- C1 `outer_leaf_size` is in OuterLeafSize.lean.

/- ## The integer grid, extending the two arms, and common-phase rounding -/

-- G1 `base_rows` (the finite replay and its coverage) is in GridBase.lean.

-- G3 `stretch_rows` is in StretchRows.lean.

-- G5 `continuous_lower` is in ContinuousLower.lean.

/- ## Finite width and deletion -/

-- `PackedUpper` is in Data.lean; W2 `packed_upper` is proved in PackedUpper.lean.

-- W4–W6 (`nearest_radius`, `error_row`, `width_of_bounds`) are proved in Width.lean.

-- T1 (`count_rate`) is proved in LargeEvent.lean.

-- T2 and T3 are proved in Probability.lean.

-- T4 (`large_event`) is proved in LargeEvent.lean.

-- H1 is proved in Probability.lean.

/-- H2. Floor and coefficient inequalities for the exact-size host. -/
theorem host_bounds (N : ℕ) (hN : 2 ^ 448 ≤ N) :
    let M := host94 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ (47 / 50 : ℝ) * Real.sqrt N := by
  let M := host94 N
  have hq : 0 < q := by norm_num [q, delta]
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) (by norm_num [q, delta]))
  have hfloor : (M : ℝ) * q ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hN' : (2 : ℝ) ^ 448 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hN'.trans (by exact_mod_cast hNM)),
    ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ q by norm_num [q, delta])
        (Nat.cast_nonneg (α := ℝ) M)
    exact_mod_cast (show (M : ℝ) ≤ 2 * N by linarith only [hh, hfloor])
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num [kappa, q, delta]) (Real.sqrt_nonneg M))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N)]
    have hk : kappa ^ 2 ≤ (47 / 50 : ℝ) ^ 2 * q := by norm_num [kappa, q, delta]
    calc kappa ^ 2 * M ≤ ((47 / 50 : ℝ) ^ 2 * q) * M :=
           mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
         _ = (47 / 50 : ℝ) ^ 2 * (M * q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)

/-- H3. The strict comparison of the two events gives a host of exactly N points. -/
theorem host_of_events (N : ℕ) (hN : 2 ^ 448 ≤ N)
    (hbad : (deletionLaw (host (host94 N)) delta).real
      {ω | containsSidon (survivors (host94 N) ω) (target (host94 N))} <
        1 / ((host94 N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (47 / 50 : ℝ) * Real.sqrt N := by
  let M := host94 N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad) ((hmass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, hMN, hk⟩ := host_bounds N hN
  exact trim_survivors (A := survivors M ω) sdiff_subset hcard.ge hMN habs (by simpa using hk)

/-- Assembly of the bound. Every input is proved; PLAN.md lists where. -/
theorem visible_gap_94 :
    ∀ N : ℕ, 2 ^ 448 ≤ N → (Erdos530FC.ell N : ℝ) < (47 / 50) * Real.sqrt N := by
  intro N hN
  have ho : OuterCover := outer_cover_of_parts (first_cover seed_facts (graph_records seed_facts))
    (outer_leaf_size terminal_census mapped_packing)
  have hg : ContinuousLower := continuous_lower (rounded_lower (stretch_rows base_rows @row_of_integer))
  have hw : FiniteWidth := width_of_bounds terminal_census (alpha_upper terminal_census)
    (packed_upper terminal_census local_reps mapped_packing transfer_budget)
    (scaled_lower hg) @error_row
  have ht : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds @tilt_rate
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event ho hw ht @count_rate (host_bounds N hN).1) exact_size_mass
  exact ell_lt_of_host hB hs

end

end ErdosSwarm.Erdos530Gap94
