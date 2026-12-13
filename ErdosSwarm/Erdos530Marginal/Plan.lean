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

All briefs are proved (no `sorry`); the library root does not import this standalone module.
The wiring of the briefs, the host lemmas H2–H3 and the final assembly are in the root-imported
[Main82.lean](Main82.lean) (namespace `ErdosSwarm.Erdos530Marginal.Main82`), which exports
`visible_gap_82` and `limsup_le`. This file restates the briefs and the target and proves them
from that module.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

/- The finite-row parameters are in `Row.lean`, and the terminal budget is in `TerminalBudget.lean`. -/

/- ## Bernoulli sums, weighted independence and marginals

`bern`, `alphaW`, `coverW`, `Selection`, `marg` and `dq` are in `Defs.lean`. -/

/- ## Lemma 1: squared marginals (new) -/

/- L1a `weighted_lowering` is proved in `Lowering.lean` (root-imported). -/

/-- L1b. Weighted graph mean `E α_w(G_b) ≤ b² α_w(G) + b(1−b) w(U)`. From L1a,
`b F'(b) ≤ 2F(b)` for `F(b) = E τ_w(G_b)`, so `F(b)/b²` decreases (the derivative argument
of `cover_moment_le`, linear instead of exponential). -/
theorem weighted_graph_mean (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bern U b (fun S => (alphaW G w S : ℝ)) ≤
      b ^ 2 * alphaW G w U + b * (1 - b) * ∑ v ∈ U, (w v : ℝ) :=
  Main82.weighted_graph_mean G w U hb0 hb1

/- L1c `bern_thin` is proved in `Thin.lean` (root-imported). -/

/-- L1d. The threshold bound (4): `∑ w_v (p_v − u)₊ ≤ (1 − u/q)² α_w(G)` for
`0 ≤ u ≤ q(1−q)`. Apply L1b conditionally after a first retention `q/a`, `a = 1 − u/q`
(L1c), to the weights `w_v 1{p_v > u}`. -/
theorem threshold_bound (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b u : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ b * (1 - b)) :
    ∑ v ∈ U, (w v : ℝ) * max (marg U b sel v - u) 0 ≤ (1 - u / b) ^ 2 * alphaW G w U :=
  Main82.threshold_bound G w U hsel hb0 hb1 hu0 hu1

/-- L1 (Lemma 1). `∑ w_v p_v² ≤ d(q) α_w(G)`: integrate L1d over `u ∈ [0, h]`, `h = q(1−q)`,
and add `(q − h)` times L1d at `u = h`. -/
theorem squared_marginals (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) :
    ∑ v ∈ U, (w v : ℝ) * marg U b sel v ^ 2 ≤ dq b * alphaW G w U :=
  Main82.squared_marginals G w U hsel hb0 hb1

/- ## Lemma 2: the marginal window (new) -/

/-- L2 (Lemma 2), (5). With `s_v = p_v/√d(q)` and `A₀ = {d : R(d) > 1}`, L1 with the
endpoint weights and L2a give `2∑(R(d) − 1)₊ ≤ 2V + D`; L1 with unit weights gives
`∑ s_v² ≤ |U|`; Gap93's `GroupWindowProof.window_ineq` at the natural width `W` finishes.
Proved from L1 by `marginal_window_of_sq` ([MarginalWindow.lean](MarginalWindow.lean)). -/
theorem marginal_window {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D : ℝ}
    {sel : Finset ℕ → Finset ℕ} {r : ℝ} (hM : 0 < M) (hU : U ⊆ host M)
    (hT : TerminalPacking M G U V D) (hsel : Selection G U sel) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : 0 < W) :
    (∑ v ∈ U, marg U r sel v) ^ 2 ≤
      dq r * (M + W) * (1 + (U.card + 2 * V + D) / W) :=
  Main82.marginal_window hM hU hT hsel hr0 hr1 hW

/- ## Concentration (new) -/

/- C `bounded_differences` (`P[f ≥ E f + t] ≤ exp(−2t²/|U|)` for `f` changing by at most one
per site) is proved in `BoundedDifferences.lean` (root-imported) from the C1 moment bound
`bounded_differences_mgf` in `BoundedDifferencesMGF.lean`. -/

/- ## Cover, terminal budget and the large event -/

/-- K. The outer cover at seed density `1/10`: the first two reductions of upper-slope §1 and
the outer packing with `J = 2`, `H = w^10 = m^(5/8)` give containers of at most `24 m` sites for
every Sidon target of size `⌈k m⌉` (Gap94 S1–S3 and C1–C2 re-run at this density). Proved in
[OuterCover.lean](OuterCover.lean) (`outer_cover_of_host`, root-imported, constants written out). -/
theorem outer_cover {M : ℕ} (_hm : LargeHost M) :
    Cover M (target M) (24 * m M) (outerCost M) :=
  outer_cover_of_host _hm

/- B `terminal_budget` (`TerminalBudget`: every final leaf at `L = ⌈m^(1/8)⌉` of a `24 m`
container has `TerminalPacking` with `(|U| + 2V + D)/M < ε²` and a small record) is proved in
`TerminalBudget.lean` (root-imported). -/

/-- T4. At the natural width `⌈ε M⌉`, L2 bounds the leaf mean by `0.10207 m`.
A surviving target needs an excess of at least `0.0003 m` after removal of the record.
The deletion-law tail and the count of the actual leaves give the strict host-size bound. -/
theorem large_event (_hk : ∀ {M : ℕ}, LargeHost M →
      Cover M (target M) (24 * m M) (outerCost M))
    (_hb : TerminalBudget) (_hl : type_of% @marginal_window)
    (_hc : type_of% @bounded_differences) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  apply large_event_of_cover _hm (_hk _hm) _hb
  intro G U V D sel hU hpack hs W hW
  exact _hl (Nat.cast_pos.mp (Real.sqrt_pos.mp _hm.sqrt_pos)) hU hpack hs
    (by norm_num [q, delta]) (by norm_num [q, delta]) hW

/- ## Host and assembly

`q_eq`, `hostM_eq`, H2 `host_bounds`, `trim_survivors'` (without `M ≤ 2N`) and H3
`host_of_events` are proved in [Main82.lean](Main82.lean). -/

/-- **Target.** For every `N ≥ 2^1024`, `ℓ(N) < (41/50)√N`. -/
theorem visible_gap_82 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (41 / 50) * Real.sqrt N :=
  Main82.visible_gap_82

end

end ErdosSwarm.Erdos530Marginal
