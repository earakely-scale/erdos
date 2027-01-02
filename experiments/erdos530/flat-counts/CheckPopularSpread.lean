import ErdosSwarm

/-!
Restates the results of `ErdosSwarm/Erdos530Marginal/PopularSpread.lean` from the root import, with the
empty host and a host without popular edges as instances, and prints the axioms.
-/

open Finset ErdosSwarm.Erdos530Marginal
open scoped Classical

/-- The marginals on a clique. -/
example (G : SimpleGraph ℕ) (U K : Finset ℕ) (hKU : K ⊆ U) (hK : G.IsClique (K : Set ℕ))
    (sel : Finset ℕ → Finset ℕ) (hsel : Selection G U sel) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∑ v ∈ K, marg U b sel v ≤ 1 - (1 - b) ^ #K :=
  sum_marg_clique_le hKU hK hsel hb0 hb1

/-- The spread weights: both conclusions for the same `w`, with components given by reachability. -/
theorem spread (G : SimpleGraph ℕ) (U : Finset ℕ) (θ L : ℕ)
    (hdeg : ∀ v ∈ U, #(U.filter (G.Adj v)) < L) (sel : Finset ℕ → Finset ℕ)
    (hsel : Selection G U sel) (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (c : ℝ) (hc : 0 ≤ c)
    (hbc : ∀ t : ℕ, 0 < t → (1 - (1 - b) ^ t) ^ 2 ≤ c * t) :
    ∃ w : ℕ → ℝ, (∀ v ∈ U, 0 ≤ w v) ∧
      ∑ v ∈ U, marg U b sel v ≤ #(walkBad G U θ L) + ∑ v ∈ U, w v ∧
      ∀ v ∈ U, ∑ x ∈ U.filter ((popularOn G U θ).Reachable v), w x ^ 2 ≤ c :=
  exists_spread_weights hdeg hsel hb0 hb1 hc hbc

/-- The constant `c = 1` is always allowed. -/
theorem one_allowed {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (t : ℕ) (ht : 0 < t) :
    (1 - (1 - b) ^ t) ^ 2 ≤ 1 * (t : ℝ) := by
  have h0 : 0 ≤ (1 - b) ^ t := pow_nonneg (by linarith) t
  have h1 : (1 - b) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

/-- The empty host, `L = 0`. -/
example : ∃ w : ℕ → ℝ, (∀ v ∈ (∅ : Finset ℕ), 0 ≤ w v) ∧
    ∑ v ∈ (∅ : Finset ℕ), marg ∅ (1 / 2) id v ≤ #(walkBad ⊥ ∅ 1 0) + ∑ v ∈ (∅ : Finset ℕ), w v ∧
    ∀ v ∈ (∅ : Finset ℕ), ∑ x ∈ (∅ : Finset ℕ).filter ((popularOn ⊥ ∅ 1).Reachable v), w x ^ 2 ≤ 1 :=
  spread ⊥ ∅ 1 0 (by simp) id (fun S _ => ⟨Subset.rfl, fun _ _ _ _ _ h => h⟩) _ (by norm_num)
    (by norm_num) 1 zero_le_one (one_allowed (by norm_num) (by norm_num))

/-- No edges at all: every component is a single site, and the rule keeps everything. -/
example (U : Finset ℕ) : ∃ w : ℕ → ℝ, (∀ v ∈ U, 0 ≤ w v) ∧
    ∑ v ∈ U, marg U (1 / 2) id v ≤ #(walkBad ⊥ U 1 1) + ∑ v ∈ U, w v ∧
    ∀ v ∈ U, ∑ x ∈ U.filter ((popularOn ⊥ U 1).Reachable v), w x ^ 2 ≤ 1 :=
  spread ⊥ U 1 1 (by simp) id (fun S _ => ⟨Subset.rfl, fun _ _ _ _ _ h => h⟩) _ (by norm_num)
    (by norm_num) 1 zero_le_one (one_allowed (by norm_num) (by norm_num))

#print axioms sum_marg_clique_le
#print axioms exists_spread_weights
