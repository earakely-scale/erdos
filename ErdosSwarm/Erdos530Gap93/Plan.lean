import ErdosSwarm

/-!
# Plan for the 93/100 row of Erdős #530 at 2^332

Interfaces for the proof in `experiments/erdos530/upper-slope2/NOTES.md` (§§1–6), which
uses the cover and refinements of `experiments/erdos530/upper-slope-threshold/NOTES.md`.
`PLAN.md` gives the briefs, the reused Gap94 lemmas and the certificate measurement.
The definitions are in the root-imported `RowParameters.lean` and `Data.lean`; proved briefs
are in root-imported modules beside them (`WidthRow.lean`: W0′; `Rows.lean`: C0, G2′).
This standalone module has open obligations (`sorry`); the library root does not import it.
The last proof below assembles the plan.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces advance chooseQuery active steps follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

/-- K1. Signed-difference count, sparse exceptional sites, disjoint triple supports and a
p-sample give containers of size `193 m` (slope2 Lemma 6). Gap94's `small_subsets_card`
counts the samples. -/
theorem sample_cover {M : ℕ} (_hm : LargeHost M) :
    Cover M (target M) (193 * m M) (sampleCost M) := by sorry

/-- R0. The generalized run agrees with the accepted one on the ordinary thresholds. -/
theorem followT_ordinary (C I : Finset ℕ) (l : ℕ) :
    followT C (Thresholds.ordinary l) I = follow C l I := by sorry

theorem final_rules : FinalRules := by sorry

theorem incidence_packing : IncidencePacking := by sorry

theorem group_window : GroupWindow := by sorry

theorem transfer_budget : TransferBudget := by sorry

/-- G1a′–G1c′. The packed Lean decoder, its soundness to the integer form of (6) with
`p_j ≤ 2^16 (Tc)_j < p_j + 5`, and the sharded replay of the 516,096 shift intervals. -/
theorem edge_rows : EdgeRows := by sorry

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

theorem base_rows : BaseRows := base_rows_of_edges edge_rows

/-- G3′. Stretch both capped arms: inserted unit charges add exactly 1 to the cost, and
image centers deeper than `192 + 135` share the interior representative. -/
theorem stretch_rows (_hb : BaseRows) : AllRows := by sorry

/-- G4′–G5′. Expand `(z-c)ᵀT(z-c) ≥ 0` (the broad tents count common windows), minimize
the scalar squares, and average the source phase with the image phase `v'`. -/
theorem continuous_lower (_hr : AllRows) : ContinuousLower := by sorry

/-- C1. Ordinary rules at `L₁` (Gap103 record `18·193/L₁`, `Q₄ ≤ 2mL₁³`,
`P₃ ≤ 18 m^{3/2} √L₁`, seed `J = 2`, `V = 0`), packing with `K₀ = 2`, `H = 3√m`, then the
first exclusion of (2) for `⌈m⌉` outsiders. -/
theorem first_leaf_size (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_he : type_of% @first_error) : FirstLeafSize := by sorry

/-- C2. Union of the narrow first-refinement outputs over the sample containers; the
leaf count is Gap103's `leaf_count_of_level`. -/
theorem outer_cover_of_parts (_hs : type_of% @sample_cover) (_hf : FirstLeafSize) :
    OuterCover := by sorry

/-- W. Lemma 7 from the window inequality, the final rules, the incidence packing with
`K₀ = 16`, `H = 6L√(m/R)`, the exclusion (2) at `R = 1`, and for `b'' < 5/6` the budget (4)
against the lower bound (5) at the certified radius nearest `1/b''`. -/
theorem width_of_bounds (_hr : FinalRules) (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_ht : TransferBudget) (_hc : ContinuousLower)
    (_hw : type_of% @width_row) : FiniteWidth := by sorry

/-- T1. Both record counts, the cover and the factor `M+1` stay below the rate. -/
theorem count_rate {M : ℕ} (_hm : LargeHost M) :
    sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) + finalCost M +
      Real.log ((M : ℝ) + 1) < rate * m M := by sorry

/-- T2. The tilt exponent exceeds the rate, using Gap78's logarithm enclosures. -/
theorem tilt_rate :
    rate ≤ (kappa - finalFrac) * Real.log tilt - (1 + eta) * Real.log (1 + q * (tilt - 1)) := by
  sorry

/-- T3. The accepted graph tail at the rational tilt. -/
theorem leaf_tail (_h : Erdos530Gap78.IndepTail) (_ht : type_of% @tilt_rate) :
    LeafTail := by sorry

/-- T4. Union bound over the outer cover and the final leaves. Counting the retained
final leaves uses the final path containment, record bounds and replay of `FinalRules`. -/
theorem large_event (_ho : OuterCover) (_hr : FinalRules) (_hw : FiniteWidth) (_ht : LeafTail)
    (_hc : type_of% @count_rate) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by sorry

/-- H1. Gap94's `exact_size_mass` with this `δ`; its proof only uses `0 < q < 1`. -/
theorem exact_size_mass (N : ℕ) :
    let M := host93 N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} := by
  sorry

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

theorem outer_cover : OuterCover :=
  outer_cover_of_parts @sample_cover
    (first_leaf_size incidence_packing group_window group_exclusion first_error)

theorem finite_width : FiniteWidth :=
  width_of_bounds final_rules incidence_packing group_window group_exclusion transfer_budget
    (continuous_lower (stretch_rows base_rows)) width_row

/-- Assembly of the proposed bound. -/
theorem visible_gap_93 :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N := by
  intro N hN
  have ht : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds tilt_rate
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event outer_cover final_rules finite_width ht @count_rate (host_bounds N hN).1)
    exact_size_mass
  exact ell_lt_of_host hB hs

end

end ErdosSwarm.Erdos530Gap93
