import ErdosSwarm

/-!
# Plan for `limsup ℓ(N)/√N < 0.9295` (Erdős #530, four-fifths split)

The proof is the 93/100 proof of `Erdos530Gap93` (slope2 §§1–6 with the threshold cover)
run at the four-fifths split of `experiments/erdos530/upper-slope-floor/NOTES.md` §2.1:
the energy certificate at gain `β = 2721/10000` for the lengths `n ≥ 300` (`R_min = 5/4`),
and the counting Lemma 2 with `ξ = 1/1024` for `4/5 ≤ b ≤ 1`. The radius mesh is `1/120`
(even lengths, `ρ = 1/240`), which gives `δ = (β - ρ²/R_min)/2 = 97951/720000`,
`q = 622049/720000` and `√q < 0.92949285`. The row is `m₀ = 2^240`,
`L₁ = 17·2^64`, `L = 2^44`, `η = 2·10⁻⁷`, `γ = 2·10⁻⁶`, `c = 0.929495`; its rational
conditions are checked by `experiments/erdos530/plan-9295/rows.py`.

`PLAN.md` gives the briefs, the reused Gap93 lemmas and the certificate measurement.
Everything that does not depend on the row constants is reused from Gap93 verbatim: the
kernel `K`/`W`, the transfer table `pay`, `localRow`, `rowCost`, `Shoulder`, the final
rules `FinalRules`, `IncidencePacking`, `GroupWindow`, `sampleCost` and `recordFrac`.
The library root does not import this module. The open declarations below are the
briefs; the assembly at the end (`visible_gap_9295`, `limsup_le`, `limsup_lt`) and the
G1c′ coverage step `base_rows_of_edges` are proved here from them.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory Filter ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap94 (Cover)
open ErdosSwarm.Erdos530Gap93 (Nodes rowCost Shoulder Thresholds leavesT FinalRules
  IncidencePacking GroupWindow sampleCost recordFrac capA capC survivors excess budgetLHS W
  localWeight)

noncomputable section

/- ## Row constants (`rows.py`, stride 2) -/

def delta : unitInterval := ⟨97951 / 720000, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)
def eta : ℝ := 2 / 10 ^ 7
def gamma : ℝ := 2 / 10 ^ 6
def kappa : ℝ := q + gamma
def beta : ℝ := 2721 / 10000
def rho : ℝ := 1 / 240
def xi : ℝ := 1 / 1024
def firstLevel : ℕ := 17 * 2 ^ 64
def lastLevel : ℕ := 2 ^ 44
/-- The coefficient of the finite statement. -/
def coeff : ℝ := 929495 / 1000000

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 240 ≤ m M
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)
/-- `f₁ = 18·193/L₁`, as in Gap93 (Gap103's record lemmas need `18 ≤ ρ L₁`). -/
def firstFrac : ℝ := 18 * 193 / firstLevel
/-- `f_l` of threshold Lemma 5 (4) at `l = 17/20`; Gap93's `finalFrac` at the new `L`. -/
def finalFrac : ℝ := recordFrac capA (17 / 20) lastLevel

/- ## The energy certificate at the four-fifths gain -/

def RowOK (n i s : ℕ) (c : Nodes n → ℝ) : Prop := rowCost n i s c ≤ n - 240 * beta

/-- Gap93's `BaseRows` at `β = 2721/10000`, every even length `n ≥ 300`, and the capped
centers (right arm `768`) at every length. -/
def BaseRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → (2 ∣ a + b ∨ b = 768) → ∀ s ≤ a + b,
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)

/-- The edge shifts `s ≤ 327` or `s > n - 327` of `BaseRows`, as in Gap93's `EdgeRows`. -/
def EdgeRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → (2 ∣ a + b ∨ b = 768) → ∀ s ≤ a + b,
    (s ≤ 327 ∨ a + b < s + 327) →
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)

def AllRows : Prop :=
  ∀ n i s : ℕ, 300 ≤ n → 2 ∣ n → 2 * i ≤ n → s ≤ n → ∃ c : Nodes n → ℝ, RowOK n i s c

/-- (5) at the even radii `R = n/240 ≥ 5/4` with gain `β = 2721/10000`. -/
def ContinuousLower : Prop :=
  ∀ n : ℕ, 300 ≤ n → 2 ∣ n → let R := (n : ℝ) / 240
    ∀ y ∈ Set.Icc (0 : ℝ) R, ∀ (neg : Bool) (c : ℝ),
      Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) R → ∀ (S : Finset ℕ) (z mass : ℕ → ℝ),
      (∀ j ∈ S, z j ∈ Set.Icc 0 R) → (∀ j ∈ S, 0 ≤ mass j) →
      2 * (∑ j ∈ S, mass j) - R + beta ≤
        (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
          ∑ j ∈ S, mass j * localWeight R neg c y (z j)

/-- Gap93's `TransferBudget` (E1′) at the even radii `R = n/240`, `n ≥ 300`. -/
def TransferBudget : Prop :=
  ∀ {M n : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ},
    0 < M → 300 ≤ n → 2 ∣ n → let R := (n : ℝ) / 240
    S ⊆ host M → B ⊆ host M → Disjoint B S → Erdos530Gap94.Matched S B A g →
    budgetLHS M R S B g ≤
      R + W 0 * R ^ 2 * (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / M

/- ## Cover, width and deletion at `m₀ = 2^240` (copies of Gap93's `Data.lean`) -/

def FirstLeafSize : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 193 * m M →
    I ⊆ C → IsSidon (I : Set ℕ) → target M ≤ I.card →
    let P := (follow C firstLevel I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < capA * m M

def OuterCover : Prop :=
  ∀ {M : ℕ}, LargeHost M →
    Cover M (target M) (capA * m M)
      (sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)))

def FiniteWidth : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ capA * m M →
    ∀ P ∈ leavesT C (Thresholds.final lastLevel),
      let a : ℝ := (P.graph.induce (P.live : Set ℕ)).indepNum
      target M ≤ P.fixed.card + a →
        a + (delta : ℝ) * ((P.live.card : ℝ) - a) < (1 + eta) * m M

/-- Tilt and separating rate. In exact rationals the row's normalized count is below
`2.77·10⁻¹²` (`rows.py`), and in 60-digit decimals the tilt exponent
`(κ - f) log y - (1 + η) log(1 + q(y - 1))` at `y = 1 + 1/64000` is `1.42026·10⁻¹¹`
(the optimum `y ≈ 1 + 1/64326`). T1 and T2 separate them with `rate = 10⁻¹¹`. -/
def tilt : ℝ := 1 + 1 / 64000
def rate : ℝ := 1 / 10 ^ 11

def finalCost (M : ℕ) : ℝ := finalFrac * m M * (1 + Real.log (capA / finalFrac))

def LeafTail : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {U : Finset ℕ}, U ⊆ host M → ∀ G : SimpleGraph ℕ,
    let a : ℝ := (G.induce (U : Set ℕ)).indepNum
    a + (delta : ℝ) * ((U.card : ℝ) - a) ≤ (1 + eta) * m M →
    (deletionLaw (host M) delta).real
      {ω | (kappa - finalFrac) * m M ≤
        ((G.induce ((U \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-rate * m M)

def host9295 (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

/- ## Briefs (open) -/

/-- G1′. The replay of the edge rows at `β = 2721/10000`, every even length `300 ≤ n ≤ 1536`
and the capped centers, with Gap93's decoder, lookup rows and record format
(`BoundaryReplay.checkEnds` with the new `limit`). -/
theorem edge_rows : EdgeRows := sorry

/-- G3′. Gap93's `stretch_rows` with the new gain and the even lengths. -/
theorem stretch_rows (h : BaseRows) : AllRows := sorry

/-- G4′–G5′. Gap93's `continuous_lower_of_rows`, whose proof passes `8 ∣ n` through. -/
theorem continuous_lower (h : AllRows) : ContinuousLower := sorry

/-- E1′. Gap93's `transfer_budget`; its proof does not use `8 ∣ n` (`_h8`). -/
theorem transfer_budget : TransferBudget := sorry

/-- W. Lemma 7 at the four-fifths split: for `b'' ≥ 4/5` the counting test with
`ξ = 1/1024`, for `b'' < 4/5` the nearest even radius `R ≥ 5/4`. -/
theorem finite_width (hr : FinalRules) (hp : IncidencePacking) (hg : GroupWindow)
    (ht : TransferBudget) (hc : ContinuousLower) : FiniteWidth := sorry

/-- C1 at `m₀ = 2^240`, `L₁ = 17·2^64`, with `ξ = 1/1024` in the first error. -/
theorem first_leaf_size (hp : IncidencePacking) (hg : GroupWindow) : FirstLeafSize := sorry

/-- C2 from K1 (`sample_cover` at `m₀ = 2^240`) and C1. -/
theorem outer_cover (h : FirstLeafSize) : OuterCover := sorry

/-- T2–T3 with the new tilt, from Gap78's `IndepTail`. -/
theorem leaf_tail (h : Erdos530Gap78.IndepTail) : LeafTail := sorry

/-- T1. -/
theorem count_rate {M : ℕ} (hm : LargeHost M) :
    sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) + finalCost M +
      Real.log ((M : ℝ) + 1) < rate * m M := sorry

/-- T4, Gap93's `large_event` with the new constants. -/
theorem large_event (ho : OuterCover) (hr : FinalRules) (hw : FiniteWidth) (ht : LeafTail)
    {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := sorry

/-- H1, Gap93's `exact_size_mass` with the new `q`. -/
theorem exact_size_mass (N : ℕ) :
    1 / ((host9295 N : ℝ) + 1) ≤
      (deletionLaw (host (host9295 N)) delta).real
        {ω | (survivors (host9295 N) ω).card = N} := sorry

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

/- ## Proved here -/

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

/-- **The finite statement.** For every `N ≥ 2^480`, `ℓ(N) < 0.929495 √N`. -/
theorem visible_gap_9295 :
    ∀ N : ℕ, 2 ^ 480 ≤ N → (Erdos530FC.ell N : ℝ) < coeff * Real.sqrt N := by
  intro N hN
  have hw : FiniteWidth :=
    finite_width Erdos530Gap93.final_rules Erdos530Gap93.incidence_packing
      Erdos530Gap93.group_window transfer_budget
      (continuous_lower (stretch_rows (base_rows_of_edges edge_rows)))
  have ho : OuterCover :=
    outer_cover (first_leaf_size Erdos530Gap93.incidence_packing Erdos530Gap93.group_window)
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event ho Erdos530Gap93.final_rules hw (leaf_tail Erdos530Gap78.indepTail_holds)
      (host_bounds N hN).1)
  exact Erdos530Gap.ell_lt_of_host hB hs

/-- The limsup bound from the finite statement. -/
theorem limsup_le :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ coeff :=
  Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap visible_gap_9295

/-- **Target.** `limsup ℓ(N)/√N < 0.9295`. -/
theorem limsup_lt :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop < 9295 / 10000 :=
  limsup_le.trans_lt (by norm_num [coeff])

end

end ErdosSwarm.Erdos530Gap9295
