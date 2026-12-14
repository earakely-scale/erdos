import ErdosSwarm

/-! Check S0 (`LimsupQ.lean`, t-eb72a522bf) of the Erdős #530 split of t-460c5d2fe7 through the
root: a limsup bound from eventual bounds at every larger coefficient, and a retention `1/K`
with `√((2 + 1/K³)/3) < c` for every `c > √(2/3)`. -/

open Filter

-- (a), restated.
example {c₀ : ℝ}
    (h : ∀ c > c₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ c₀ :=
  ErdosSwarm.Erdos530Marginal.limsup_le_of_forall_gt h

-- (b), restated.
example {c : ℝ} (hc : Real.sqrt (2 / 3) < c) :
    ∃ K : ℕ, 64 ≤ K ∧ Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3) < c :=
  ErdosSwarm.Erdos530Marginal.exists_K_of_gt hc

-- An instance of (a): Main82's eventual bound at `41/50` gives the bound at every `c ≥ 41/50`,
-- hence `limsup ≤ 41/50` again.
example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 41 / 50 :=
  ErdosSwarm.Erdos530Marginal.limsup_le_of_forall_gt fun _ hc =>
    ⟨2 ^ 1024, fun N hN => (ErdosSwarm.Erdos530Marginal.Main82.visible_gap_82 N hN).trans_le
      (mul_le_mul_of_nonneg_right hc.le (Real.sqrt_nonneg _))⟩

-- An instance of (b): `c = 82/100 > √(2/3) ≈ 0.8165`.
example : ∃ K : ℕ, 64 ≤ K ∧ Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3) < 82 / 100 :=
  ErdosSwarm.Erdos530Marginal.exists_K_of_gt (by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num)

/-- info: 'ErdosSwarm.Erdos530Marginal.limsup_le_of_forall_gt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.limsup_le_of_forall_gt

/-- info: 'ErdosSwarm.Erdos530Marginal.exists_K_of_gt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.exists_K_of_gt
