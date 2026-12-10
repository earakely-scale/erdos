import ErdosSwarm.Erdos530Gap96.Main96
import ErdosSwarm.Erdos530Gap94.Census
import ErdosSwarm.Erdos530Gap94.AlphaUpper
import ErdosSwarm.Erdos530Gap94.GridRows
import ErdosSwarm.Erdos530Gap94.LargeEvent
import ErdosSwarm.Erdos530Gap94.LocalReps
import ErdosSwarm.Erdos530Gap94.OuterCover
import ErdosSwarm.Erdos530Gap94.ScaledLower
import ErdosSwarm.Erdos530Gap94.SeedFacts
import ErdosSwarm.Erdos530Gap94.Probability
import ErdosSwarm.Erdos530Gap94.Transfer

/-!
# Finite 47/50 row for Erdős #530

Interfaces for the proof in `experiments/erdos530/upper-slope/NOTES.md`.
`PLAN.md` gives the proof outlines, dependencies, and finite grid measurements.
The remaining proof obligations are assembled in the last theorem below.
The library root exports the shared definitions, seed difference graph bound,
terminal census, terminal independence bound, local representation bounds,
outer cover assembly, large-event union bound, scaled lower bound, endpoint transfer and deletion
probability lemmas.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves isoR)
open ErdosSwarm.Erdos530Gap96 (progCount tent)
open scoped Classical

noncomputable section

/-- S2. A single decoder per seed works for all independent targets in its graph.
The terminal remainder and the positive answers suffice to reconstruct a container. -/
def GraphRecords : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ T ⊆ host M, IsSidon (T : Set ℕ) → T.card = firstSize M →
    ∃ decode : Finset ℕ → Finset ℕ, ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
      ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
        J ⊆ F ∪ decode F ∧ decode F ⊆ host M \ T ∧
        ((decode F).card : ℝ) ≤ 4 * M / (T.card : ℝ)

theorem graph_records (_h : SeedFacts) : GraphRecords := by sorry

/-- S3. Count size-h seeds and positive-answer sets, then take their decoded unions. -/
theorem first_cover (_hs : SeedFacts) (_hr : GraphRecords) {M : ℕ} (_hm : LargeHost M) :
    Cover M (outerSize M) (6 * w M ^ 18) (firstCost M) := by sorry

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

def loss (B S : Finset ℕ) (L : ℕ) (J H P Q : ℝ) : ℝ :=
  8 * (B.card : ℝ) ^ 2 * J * S.card / H ^ 2 +
    B.card * (L : ℝ) * (1 + 300 * J + 8 * H) + 48 * P + 100 * Q

def MappedPacking : Prop :=
  ∀ {U S B : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {J H : ℝ},
    S ⊆ U → G.IsIndepSet (S : Set ℕ) → B ⊆ U \ S → RepBound S J →
    (∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) → 1 ≤ H → 2 * (B.card : ℝ) * J ≤ H ^ 2 →
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤ loss B S L J H (progCount U) (edgeFreeQuadruples G U).card

/-- P1. Use the public partner-returning core before the Gap96 wrapper
projects its conclusion to a bound of two incidences per distance. -/
theorem mapped_packing : MappedPacking := by
  intro U S B G L J H hSU hind hBU hrep hdeg hH hsep
  obtain ⟨Λ, Z, hZB, hZ, _, hinv, hlight, huniq⟩ :=
    Erdos530Gap96.packed_heavy_list_of_common_hits
      (fun _ _ h => Erdos530Gap96.card_hits_inter_le hrep.1 hrep.2 h) hH hsep
  have hsmall : B \ Z ⊆ B := sdiff_subset
  have hit := fun g => Erdos530Gap103.hits_mono (S := S) hsmall g
  obtain ⟨A, g, hA, hbad, havoid, hpartner⟩ := Erdos530Gap96.Discard96.discard_core
    hSU hind (hsmall.trans hBU) hrep.1 hrep.2 hdeg hinv
    (fun g hg => (Nat.cast_le.mpr (card_le_card (hit g))).trans_lt (hlight g hg))
    (fun x hx g hg k hk hxg hxk => huniq x hx g hg k hk (hit g hxg) (hit k hxk))
  have hAB : A ⊆ B ×ˢ S := hA.trans (product_subset_product_left hsmall)
  refine ⟨A, g, ⟨hAB, havoid, hpartner⟩, ?_⟩
  have hcard : ((B ×ˢ S) \ A).card = Z.card * S.card + ((((B \ Z) ×ˢ S) \ A).card) := by
    have h₁ := card_sdiff_add_card_eq_card hAB
    have h₂ := card_sdiff_add_card_eq_card hA
    have h₃ := congrArg (· * S.card) (card_sdiff_add_card_eq_card hZB)
    simp only [card_product, Nat.add_mul] at h₁ h₂ h₃
    omega
  have hJ : 0 ≤ J := (Nat.cast_nonneg _).trans (hrep.1 1 one_pos)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hprod : ((B \ Z).card : ℝ) * L * (1 + 4 * J + 4 * H) ≤
      B.card * (L : ℝ) * (1 + 300 * J + 8 * H) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsmall)) hL
    · linarith
    · linarith
    · positivity
  rw [hcard, Nat.cast_add, Nat.cast_mul]
  unfold loss
  have hz := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg S.card)
  rw [div_mul_eq_mul_div] at hz
  have hP : (0 : ℝ) ≤ progCount U := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ (edgeFreeQuadruples G U).card := Nat.cast_nonneg _
  linarith only [hz, hbad, hprod, hP, hQ]

-- `OuterLeafSize`, `OuterCover` and C2 `outer_cover_of_parts` are in OuterCover.lean.

/-- C1. First refinement of a seed container. Only targets of size at least
`outerSize M` need a narrow output. -/
theorem outer_leaf_size (_hc : Census) (_hp : MappedPacking) : OuterLeafSize := by sorry

/- ## The integer grid, extending the two arms, and common-phase rounding -/

/-- G1. The finite replay and its coverage, including off-stride stretching bases. -/
theorem base_rows : BaseRows := by sorry

/-- G3. Insert unit charges at the cuts. Track the common shift price as the
endpoint pulses move apart. -/
theorem stretch_rows (_hb : BaseRows) (_hd : type_of% @row_of_integer) : AllRows := by sorry

/-- G5. Simultaneously round the center and all atoms. Keep their endpoint
weights at their physical positions while interpolating both kernels. -/
theorem continuous_lower (_hg : RoundedLower) : ContinuousLower := by sorry

/- ## Finite width and deletion -/

def PackedUpper : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), ∀ S ⊆ P.live, P.graph.IsIndepSet (S : Set ℕ) →
    (S.card : ℝ) ≤ 2 * m M → ∀ B ⊆ P.live \ S, ∀ R ∈ Set.Icc 1 maxRadius,
    (B.card : ℝ) ≤ 2 * m M / R →
      ∃ g : ℕ → Bool × ℤ, totalScore M R S B g ≤ R + incidenceError (w M) R

/-- W2. Substitute the final census and H = w¹² into (1) and (5). -/
theorem packed_upper (_hc : Census) (_hr : LocalReps) (_hp : MappedPacking)
    (_hb : TransferBudget) : PackedUpper := by sorry

/-- W4. The closest multiple of 1/80 to 1/b, including b = 1 and ties. -/
theorem nearest_radius {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ n : ℕ, 320 ≤ n ∧ 4 ∣ n ∧ |(n : ℝ) / 320 - 1 / b| ≤ rho := by
  let k := ⌊80 / b + 1 / 2⌋₊
  have hu : (80 : ℝ) ≤ 80 / b := (le_div_iff₀ hb).mpr (by linarith)
  have hlo : (k : ℝ) ≤ 80 / b + 1 / 2 := Nat.floor_le (by positivity)
  have hhi : 80 / b + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 80 ≤ k := Nat.le_floor (by push_cast; linarith)
  refine ⟨4 * k, by omega, dvd_mul_right _ _, ?_⟩
  rw [abs_le]
  push_cast
  unfold rho
  rw [show 80 / b = 80 * (1 / b) by ring] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

/-- W5. Equation (11) has enough slack at both endpoints of this radius interval. -/
theorem error_row {M : ℕ} (hm : LargeHost M) {R : ℝ} (hR : R ∈ Set.Icc 1 maxRadius) :
    incidenceError (w M) R < 2 * eta * (1 - rho) * R := by
  let t : ℝ := 2 ^ 14
  have ht : 0 < t := by norm_num [t]
  have hw : t ≤ w M := (scale_facts hm).1
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR.1
  have peak : W 0 = 9410 / 93 := by norm_num [W, tent]
  let A := 1536 / t ^ 4
  let B := 8 * (1 / t ^ 14 + 3600 / t ^ 10 + 8 / t ^ 2)
  let C := 7680 / t ^ 7 + 6656 / t ^ 10 + 2 / t ^ 16
  have hABC : (9410 / 93 : ℝ) * (A + B + maxRadius * C) < 2 * eta * (1 - rho) := by
    norm_num [A, B, C, t, maxRadius, delta, eta, rho]
  have hA : A ≤ R * A := le_mul_of_one_le_left (by dsimp [A]; positivity) hR.1
  have hC : R * C ≤ maxRadius * C := mul_le_mul_of_nonneg_right hR.2 (by dsimp [C]; positivity)
  calc incidenceError (w M) R ≤ incidenceError t R := by
         unfold incidenceError
         rw [peak]
         gcongr
       _ = (9410 / 93) * (A + R * B + R * (R * C)) := by
         dsimp [incidenceError, A, B, C]; rw [peak]; ring
       _ ≤ (9410 / 93) * (R * A + R * B + R * (maxRadius * C)) :=
         mul_le_mul_of_nonneg_left
           (add_le_add (add_le_add hA le_rfl) (mul_le_mul_of_nonneg_left hC hR₀.le)) (by norm_num)
       _ = (9410 / 93) * (A + B + maxRadius * C) * R := by ring
       _ < _ := mul_lt_mul_of_pos_right hABC hR₀

/-- W6. If the width fails, select ceil(bm) outsiders for
b = (1 - α/m + η)/δ. The two bounds on the same weighted score contradict W5. -/
theorem width_of_bounds (_hc : Census) (_ha : AlphaUpper) (_hu : PackedUpper)
    (_hl : ScaledLower) (_he : type_of% @error_row) : FiniteWidth := by sorry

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

/-- Assembly of the proposed bound. The open obligations are listed in PLAN.md. -/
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
