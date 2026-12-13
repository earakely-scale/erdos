import ErdosSwarm

/-! Check the marginal window (Lemma 2, (5)) for Erdős #530 through the library root. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal

/-- Plan.lean's `marginal_window` conclusion from L1 for every natural weight. -/
example {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D : ℝ}
    {sel : Finset ℕ → Finset ℕ} {r : ℝ} (hM : 0 < M) (hU : U ⊆ host M)
    (hT : TerminalPacking M G U V D) (hsel : Selection G U sel) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : 0 < W)
    (hL1 : ∀ w : ℕ → ℕ, ∑ v ∈ U, (w v : ℝ) * marg U r sel v ^ 2 ≤ dq r * alphaW G w U) :
    (∑ v ∈ U, marg U r sel v) ^ 2 ≤
      dq r * (M + W) * (1 + (U.card + 2 * V + D) / W) :=
  marginal_window_of_sq hM hU hT hsel hr0 hr1 hW hL1

/-- The same with L1 taken from the root's `squared_marginals_of_threshold`, leaving only the
threshold bound L1d as a hypothesis. -/
example {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D : ℝ}
    {sel : Finset ℕ → Finset ℕ} {r : ℝ} (hM : 0 < M) (hU : U ⊆ host M)
    (hT : TerminalPacking M G U V D) (hsel : Selection G U sel) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : 0 < W)
    (hL1d : ∀ w : ℕ → ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ r * (1 - r) →
      ∑ v ∈ U, (w v : ℝ) * max (marg U r sel v - u) 0 ≤ (1 - u / r) ^ 2 * alphaW G w U) :
    (∑ v ∈ U, marg U r sel v) ^ 2 ≤
      dq r * (M + W) * (1 + (U.card + 2 * V + D) / W) :=
  marginal_window_of_sq hM hU hT hsel hr0 hr1 hW fun w =>
    squared_marginals_of_threshold G w U hsel hr0 hr1 fun u hu0 hu1 => hL1d w u hu0 hu1

/-- The core for any nonnegative `p`: an empty vertex set gives `0 ≤ δ(M + W)(1 + (2V + D)/W)`
whenever the endpoint bound holds. -/
example {M W : ℕ} (G : SimpleGraph ℕ) {V D : ℝ} (hW : 0 < W)
    (hend : ∀ A₀ ⊆ Icc 1 M,
      (alphaW G (fun v => ((∅ : Finset ℕ).filter fun z => Nat.dist z v ∈ A₀).card) ∅ : ℝ) ≤
        2 * A₀.card + 2 * V + D) :
    (0 : ℝ) ≤ 1 * (M + W) * (1 + ((∅ : Finset ℕ).card + 2 * V + D) / W) := by
  have h := MarginalWindowProof.window_core (p := fun _ => 0) (δ := 1) (empty_subset (host M))
    hW zero_le_one (fun _ _ => le_rfl) (fun w => by simp) hend
  simpa using h

/-- info: 'ErdosSwarm.Erdos530Marginal.marginal_window_of_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.marginal_window_of_sq

/-- info: 'ErdosSwarm.Erdos530Marginal.MarginalWindowProof.window_core' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.MarginalWindowProof.window_core
