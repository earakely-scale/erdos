import ErdosSwarm.Erdos530Gap93.TransferBudget
import ErdosSwarm.Erdos530Gap93.ContinuousLower
import ErdosSwarm.Erdos530Gap93.LargeEvent
import ErdosSwarm.Erdos530Gap93.FinalRules
import ErdosSwarm.Erdos530Gap93.OuterCover
import ErdosSwarm.Erdos530Gap93.FirstLeafSize
import ErdosSwarm.Erdos530Gap93.SampleCover
import ErdosSwarm.Erdos530Gap93.IncidencePacking
import ErdosSwarm.Erdos530Gap93.GroupWindow
import ErdosSwarm.Erdos530Gap93.WidthRow
import ErdosSwarm.Erdos530Gap93.Rows
import ErdosSwarm.Erdos530Gap.Assembly
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# Assembly of the 93/100 row of Erdős #530 from the edge rows

This is the finished part of `Plan.lean`'s assembly, moved into the library root. The only
open obligation of the 93/100 plan is G1a′–G1c′ `edge_rows : EdgeRows`, the replay of the
edge certificates. Every other brief is proved in a root-imported module (see `PLAN.md`).

* G1c′ coverage (`base_rows_of_edges`). The kernel and the transfer table vanish from radius
  `192`, and the depth is clipped at `135` (`K_eq_zero`, `pay_eq_zero`, `pay_deep`). So a local
  row does not depend on an interior image center `327 ≤ s ≤ n − 327` (`localRow_interior`),
  and the edge rows give every base row.
* `finite_width_of_edge_rows`: Lemma 7 (`width_of_bounds`) from the final rules, P4, G2, the
  group exclusion, E1′, G3′–G5′ applied to the base rows, and W0′.
* `outer_cover`: C2 from K1 and C1.
* H2 `host_bounds` and H3 `host_of_events`: the exact-size host of `N` points.
* `visible_gap_93_of_edge_rows`: `EdgeRows → ∀ N ≥ 2^332, ℓ(N) < (93/100)√N`. It combines
  T3 (`leaf_tail`), T4 (`large_event`), T1 (`count_rate`) and H1 (`exact_size_mass`).

`Plan.lean` keeps `edge_rows` as its only open obligation and closes `visible_gap_93` with
`visible_gap_93_of_edge_rows edge_rows`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces advance chooseQuery active steps follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

theorem K_eq_zero {r : ℕ} (hr : 192 ≤ r) : K r = 0 := by
  have h0 : r ≠ 0 := by omega
  have h1 : 42 - r = 0 := by omega
  have h2 : 108 - r = 0 := by omega
  have h3 : 132 - r = 0 := by omega
  have h4 : 156 - r = 0 := by omega
  have h5 : 192 - r = 0 := by omega
  simp [K, broad, tents, h0, h1, h2, h3, h4, h5]

theorem pay_eq_zero {r : ℕ} (hr : 192 ≤ r) (t : ℕ) : pay r t = 0 := by
  simp [pay, payNum, hr]

/-- The transfer table only reads the depth through `min t 135`. -/
theorem pay_deep {r t : ℕ} (ht : 135 ≤ t) : pay r t = pay r 135 := by
  simp [pay, payNum, min_eq_right ht]

/-- G1c′ coverage. The kernel and the table vanish from radius `192`, and the depth is
clipped at `135`, so a local row does not depend on an image center `327 ≤ s ≤ n - 327`. -/
theorem localRow_deep {n i s : ℕ} (hs : 327 ≤ s) (hsn : s + 327 ≤ n) (j : Nodes n) :
    localRow n i s j = if Nat.dist j.val i < 192 then
      240 * K (Nat.dist j.val i) + pay (Nat.dist j.val i) (min i (n - i)) -
        pay (Nat.dist j.val i) 135 else 0 := by
  have hj := j.isLt
  have hdist : Nat.dist j.val i = j.val - i + (i - j.val) := rfl
  unfold localRow
  dsimp only
  split_ifs with himg hr hr
  · congr 1
    apply pay_deep
    simp only [depthAt]
    omega
  · simp [K_eq_zero (not_lt.mp hr), pay_eq_zero (not_lt.mp hr)]
  · exfalso
    exact himg ⟨by omega, by omega⟩
  · simp [K_eq_zero (not_lt.mp hr)]

theorem localRow_interior {n i s : ℕ} (hs : 327 ≤ s) (hsn : s + 327 ≤ n) :
    localRow n i s = localRow n i 327 := by
  funext j
  rw [localRow_deep hs hsn, localRow_deep le_rfl (by omega)]

/-- G1c′ coverage: the interior image centers share the row of `s = 327`. -/
theorem base_rows_of_edges (h : EdgeRows) : BaseRows := by
  intro a b hab hb hn h8 s hs
  by_cases he : s ≤ 327 ∨ a + b < s + 327
  · exact h a b hab hb hn h8 s hs he
  · simp only [not_or, not_le, not_lt] at he
    obtain ⟨c, hc, h1, h2⟩ := h a b hab hb hn h8 327 (by omega) (Or.inl le_rfl)
    refine ⟨c, ?_, h1, h2⟩
    unfold RowOK rowCost at hc ⊢
    rwa [localRow_interior he.1.le he.2]

/-- H2. Floor and coefficient inequalities for the exact-size host. -/
theorem host_bounds (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    let M := host93 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ (93 / 100 : ℝ) * Real.sqrt N := by
  let M := host93 N
  have hq : 0 < q := by norm_num [q, delta]
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) (by norm_num [q, delta]))
  have hfloor : (M : ℝ) * q ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hN' : (2 : ℝ) ^ 332 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hN'.trans (by exact_mod_cast hNM)),
    ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ q by norm_num [q, delta])
        (Nat.cast_nonneg (α := ℝ) M)
    exact_mod_cast (show (M : ℝ) ≤ 2 * N by linarith only [hh, hfloor])
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num [kappa, gamma, q, delta]) (Real.sqrt_nonneg M))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N)]
    have hk : kappa ^ 2 ≤ (93 / 100 : ℝ) ^ 2 * q := by norm_num [kappa, gamma, q, delta]
    calc kappa ^ 2 * M ≤ ((93 / 100 : ℝ) ^ 2 * q) * M :=
           mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
         _ = (93 / 100 : ℝ) ^ 2 * (M * q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)

/-- H3. The strict comparison of the two events gives a host of exactly N points. -/
theorem host_of_events (N : ℕ) (hN : 2 ^ 332 ≤ N)
    (hbad : (deletionLaw (host (host93 N)) delta).real
      {ω | containsSidon (survivors (host93 N) ω) (target (host93 N))} <
        1 / ((host93 N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (93 / 100 : ℝ) * Real.sqrt N := by
  let M := host93 N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad) ((hmass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, hMN, hk⟩ := host_bounds N hN
  exact trim_survivors (A := survivors M ω) sdiff_subset hcard.ge hMN habs (by simpa using hk)

/-- C2 from K1 and C1. -/
theorem outer_cover : OuterCover :=
  outer_cover_of_parts @sample_cover
    (first_leaf_size incidence_packing group_window group_exclusion first_error)

/-- Lemma 7 from the edge rows: every other input is proved. -/
theorem finite_width_of_edge_rows (h : EdgeRows) : FiniteWidth :=
  width_of_bounds final_rules incidence_packing group_window group_exclusion transfer_budget
    (continuous_lower (stretch_rows (base_rows_of_edges h))) width_row

/-- The 93/100 bound of Erdős #530 from `2^332`, given the edge rows (G1a′–G1c′). -/
theorem visible_gap_93_of_edge_rows (h : EdgeRows) :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N := by
  intro N hN
  have ht : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds tilt_rate
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event outer_cover final_rules (finite_width_of_edge_rows h) ht @count_rate
      (host_bounds N hN).1)
    exact_size_mass
  exact ell_lt_of_host hB hs

end

end ErdosSwarm.Erdos530Gap93
