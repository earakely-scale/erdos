import ErdosSwarm

/-!
# Plan for the squared-marginal bound `ℓ(N) < (41/50)√N` from `2^1024` (Erdős #530)

Interfaces for the proof in `experiments/erdos530/upper-push/NOTES.md` ("A graph inequality
for inclusion probabilities", "From distance packing to the new coefficient", "Explicit
finite rows"), checked line by line in `upper-push/VERIFY.md` and red-teamed in
`upper-push/REDTEAM.md`. The row is the retention `q = 1/64` (deletion `δ = 63/64`), whose
limit coefficient is `√((2 + q³)/3) < 0.81650`. The clean target `41/50` allows the target
density `k = 1024/10000 < (41/50)·√q = 0.1025`, which exceeds `√d(q) = 0.1020622` by
`3.4·10⁻⁴`: room for the record, window and concentration errors.
`PLAN.md` gives the briefs, the reused Gap93/Gap94 lemmas and the size comparison.

This standalone module has open obligations (`sorry`); the library root does not import it.
The host lemmas H2–H3 and the final assembly are proved here from the briefs.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap94 (Cover Matched)
open ErdosSwarm.Erdos530Gap93 (excess)
open scoped Classical

noncomputable section

/- ## Row constants (upper-push "Explicit finite rows", retention `q = 1/64`) -/

/-- Deletion probability `63/64`, so the retention is `q = 1/64`. -/
def delta : unitInterval := ⟨63 / 64, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)
/-- The target density `k`: `k² < (41/50)² q`, and `k − (1 + ε)√d(q) > 3·10⁻⁴` (the gap `g`). -/
def kappa : ℝ := 1024 / 10000
/-- The window error `ε` of (5) at the width `W = ⌈ε M⌉`. -/
def eps : ℝ := 1 / 10 ^ 8

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 512 ≤ m M
/-- The forbidden Sidon size `⌈k m⌉`. -/
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)
def survivors (M : ℕ) (ω : Mask (host M)) := host M \ deleted (host M) ω
/-- The host `[1, ⌊N/q⌋] = [1, 64N]`. -/
def hostM (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

/- ## Bernoulli sums, weighted independence and marginals -/

/-- `E_b f(S)` for a Bernoulli(`b`) subset `S` of `U`, as a finite sum. -/
def bern (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, b ^ S.card * (1 - b) ^ (U.card - S.card) * f S

/-- `α_w(G[T])`: the largest weight of an independent subset of `T`. -/
def alphaW (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : ℕ :=
  (T.powerset.filter fun S : Finset ℕ => G.IsIndepSet (S : Set ℕ)).sup
    fun S : Finset ℕ => ∑ v ∈ S, w v

/-- `τ_w(G[T]) = w(T) − α_w(G[T])`, the least weight of a vertex cover of `G[T]`. -/
def coverW (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : ℕ :=
  (∑ v ∈ T, w v) - alphaW G w T

/-- A selection rule: an independent subset of every retained set. -/
def Selection (G : SimpleGraph ℕ) (U : Finset ℕ) (sel : Finset ℕ → Finset ℕ) : Prop :=
  ∀ S ⊆ U, sel S ⊆ S ∧ G.IsIndepSet (sel S : Set ℕ)

/-- The marginal `p_v = P(v ∈ sel S)` for a Bernoulli(`b`) subset `S` of `U`. -/
def marg (U : Finset ℕ) (b : ℝ) (sel : Finset ℕ → Finset ℕ) (v : ℕ) : ℝ :=
  bern U b fun S => if v ∈ sel S then 1 else 0

/-- The squared-marginal coefficient `d(q) = q(2 + q³)/3`. -/
def dq (b : ℝ) : ℝ := b * (2 + b ^ 3) / 3

/- ## Lemma 1: squared marginals (new) -/

/-- L1a. Weighted lowering: deleting the vertices of `T` one at a time lowers `τ_w` by at most
`2τ_w` in total. Blow `v` up into `w v` copies; `exists_vertexCover_kernel` on the blow-up
gives a witness of at most `2τ_w` copies, and deleting `v` lowers `τ_w` by at most the
number of its copies in the witness (`card_cover_lowering_le` is the unit-weight case). -/
theorem weighted_lowering (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    ∑ v ∈ T, (coverW G w T - coverW G w (T.erase v)) ≤ 2 * coverW G w T := by
  sorry

/-- L1b. Weighted graph mean `E α_w(G_b) ≤ b² α_w(G) + b(1−b) w(U)`. From L1a,
`b F'(b) ≤ 2F(b)` for `F(b) = E τ_w(G_b)`, so `F(b)/b²` decreases (the derivative argument
of `cover_moment_le`, linear instead of exponential). -/
theorem weighted_graph_mean (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bern U b (fun S => (alphaW G w S : ℝ)) ≤
      b ^ 2 * alphaW G w U + b * (1 - b) * ∑ v ∈ U, (w v : ℝ) := by
  sorry

/-- L1c. Thinning: a Bernoulli(`c`) subset of a Bernoulli(`a`) subset is Bernoulli(`ac`). -/
theorem bern_thin (U : Finset ℕ) {a c : ℝ} (f : Finset ℕ → ℝ) :
    bern U (a * c) f = bern U a (fun T => bern T c f) := by
  sorry

/-- L1d. The threshold bound (4): `∑ w_v (p_v − u)₊ ≤ (1 − u/q)² α_w(G)` for
`0 ≤ u ≤ q(1−q)`. Apply L1b conditionally after a first retention `q/a`, `a = 1 − u/q`
(L1c), to the weights `w_v 1{p_v > u}`. -/
theorem threshold_bound (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b u : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ b * (1 - b)) :
    ∑ v ∈ U, (w v : ℝ) * max (marg U b sel v - u) 0 ≤ (1 - u / b) ^ 2 * alphaW G w U := by
  sorry

/-- L1 (Lemma 1). `∑ w_v p_v² ≤ d(q) α_w(G)`: integrate L1d over `u ∈ [0, h]`, `h = q(1−q)`,
and add `(q − h)` times L1d at `u = h`. -/
theorem squared_marginals (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) :
    ∑ v ∈ U, (w v : ℝ) * marg U b sel v ^ 2 ≤ dq b * alphaW G w U := by
  sorry

/- ## Lemma 2: the marginal window (new) -/

/-- The endpoint weight of a distance set `A₀`: `w_v = #{z ∈ U : |z − v| ∈ A₀}`. -/
def endW (U A₀ : Finset ℕ) (v : ℕ) : ℕ := (U.filter fun z => Nat.dist z v ∈ A₀).card

/-- The terminal hypotheses of Lemma 2: every independent seed has excess at most `V`, and
packing discards at most `D` incidences (Gap93 `IncidencePacking` with `FinalRules`). -/
def TerminalPacking (M : ℕ) (G : SimpleGraph ℕ) (U : Finset ℕ) (V D : ℝ) : Prop :=
  ∀ S ⊆ U, G.IsIndepSet (S : Set ℕ) → excess M S ≤ V ∧
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S (U \ S) A g ∧
      ((((U \ S) ×ˢ S) \ A).card : ℝ) ≤ D

/-- L2a, (6). `α_w(G) ≤ 2|A₀| + 2V + D` for the endpoint weights: count each independent
seed's weight by distance (one internal pair per seed distance, at most two matched cross
incidences per other distance, `GroupWindowProof.fiber_card_le_two`). -/
theorem endpoint_weight {M : ℕ} {G : SimpleGraph ℕ} {U A₀ : Finset ℕ} {V D : ℝ}
    (hU : U ⊆ host M) (hT : TerminalPacking M G U V D) (hA : A₀ ⊆ Icc 1 M) :
    (alphaW G (endW U A₀) U : ℝ) ≤ 2 * A₀.card + 2 * V + D := by
  sorry

/-- L2 (Lemma 2), (5). With `s_v = p_v/√d(q)` and `A₀ = {d : R(d) > 1}`, L1 with the
endpoint weights and L2a give `2∑(R(d) − 1)₊ ≤ 2V + D`; L1 with unit weights gives
`∑ s_v² ≤ |U|`; Gap93's `GroupWindowProof.window_ineq` at the natural width `W` finishes. -/
theorem marginal_window {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D : ℝ}
    {sel : Finset ℕ → Finset ℕ} {r : ℝ} (hM : 0 < M) (hU : U ⊆ host M)
    (hT : TerminalPacking M G U V D) (hsel : Selection G U sel) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : 0 < W) :
    (∑ v ∈ U, marg U r sel v) ^ 2 ≤
      dq r * (M + W) * (1 + (U.card + 2 * V + D) / W) := by
  sorry

/- ## Concentration (new) -/

/-- C. Bounded differences on the Bernoulli cube: if adding or removing one site changes `f`
by at most one, then `P[f ≥ E f + t] ≤ exp(−2t²/|U|)`. Applied to `α(G[S])`. Doob martingale
over the sites with Mathlib's `measure_sum_ge_le_of_hasCondSubgaussianMGF` (Azuma–Hoeffding). -/
theorem bounded_differences (U : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ S ⊆ U, ∀ v ∈ U, |f (insert v S) - f (S.erase v)| ≤ 1) {b t : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (ht : 0 ≤ t) :
    bern U b (fun S => if bern U b f + t ≤ f S then 1 else 0) ≤
      Real.exp (-2 * t ^ 2 / U.card) := by
  sorry

/- ## Cover, terminal budget and the large event -/

/-- Log count of the outer cover at seed density `1/10` (upper-slope §5 (12)). -/
def outerCost (M : ℕ) : ℝ := m M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
  Real.log (m M))

/-- K. The outer cover at seed density `1/10`: the first two reductions of upper-slope §1 and
the outer packing with `J = 2`, `H = m^(5/8)` give containers of at most `24 m` sites for every
Sidon target of size `⌈k m⌉` (Gap94 S1–S3 and C1–C2 re-run at this density). -/
theorem outer_cover {M : ℕ} (_hm : LargeHost M) :
    Cover M (target M) (24 * m M) (outerCost M) := by
  sorry

/-- B. The terminal budget at the final level `L = ⌈m^(1/8)⌉`: every leaf of Gap93's
final refinement of a `24 m` container has `TerminalPacking` with
`(|U| + 2V + D)/M < ε²` (upper-push "Explicit finite rows"; Gap93 `final_rules`,
`incidence_packing`). -/
def TerminalBudget : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 24 * m M →
    ∀ P ∈ Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
      ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
        ((P.live.card : ℝ) + 2 * V + D) / M < eps ^ 2 ∧
        (P.fixed.card : ℝ) ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M

theorem terminal_budget : TerminalBudget := by
  sorry

/-- T4. The union bound over containers and final leaves: on each leaf the mean of
`α(G_q)` is at most `(1 + ε)√d(q) m` (L2 at `W = ⌈εM⌉`, maximum independent set with ties broken
by vertex order), a surviving target needs `α(G_q) ≥ (k − f) m`, and C bounds the excess
by `exp(−2g² m/24)`; `finite.py`'s entropy budget makes the total `< 1/(M+1)`. -/
theorem large_event (_hk : ∀ {M : ℕ}, LargeHost M →
      Cover M (target M) (24 * m M) (outerCost M))
    (_hb : TerminalBudget) (_hl : type_of% @marginal_window)
    (_hc : type_of% @bounded_differences) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  sorry

/-- H1. Gap93's `exact_size_mass` with this `δ`; its proof uses only `0 < q < 1`. -/
theorem exact_size_mass (N : ℕ) :
    let M := hostM N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} := by
  sorry

/- ## Host and assembly (proved) -/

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
        1 / ((hostM N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B : Finset ℕ, B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (41 / 50 : ℝ) * Real.sqrt N := by
  let M := hostM N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad)
      ((hmass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, _, hk⟩ := host_bounds N hN
  obtain ⟨B, -, hB, hs⟩ := trim_survivors' (A := survivors M ω) hcard.ge habs
    (by simpa using hk)
  exact ⟨B, hB, hs⟩

/-- **Target.** For every `N ≥ 2^1024`, `ℓ(N) < (41/50)√N`. -/
theorem visible_gap_82 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (41 / 50) * Real.sqrt N := by
  intro N hN
  obtain ⟨B, hB, hs⟩ := host_of_events N hN
    (large_event outer_cover terminal_budget @marginal_window @bounded_differences
      (host_bounds N hN).1)
    exact_size_mass
  exact ell_lt_of_host hB hs

end

end ErdosSwarm.Erdos530Marginal
