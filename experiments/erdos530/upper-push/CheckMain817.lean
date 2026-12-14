import ErdosSwarm

/-! Check the root export `Main817` of the Erdős #530 squared-marginal row at `κ' = 10212/10⁵`
through the root: `ℓ(N) < (817/1000)√N` for every `N ≥ 2^1024`, and
`limsup ℓ(N)/√N ≤ 817/1000`. -/

open Filter

-- `visible_gap_817`, statement verbatim, from the root export.
example : ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (817 / 1000) * Real.sqrt N :=
  ErdosSwarm.Erdos530Marginal.Main817.visible_gap_817

-- `limsup_le_817`, statement verbatim, from the root export.
example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 817 / 1000 :=
  ErdosSwarm.Erdos530Marginal.Main817.limsup_le_817

-- The new coefficient improves `Main82`'s `41/50`.
example : (817 / 1000 : ℝ) < 41 / 50 := by norm_num

/-- info: 'ErdosSwarm.Erdos530Marginal.Main817.visible_gap_817' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.Main817.visible_gap_817

/-- info: 'ErdosSwarm.Erdos530Marginal.Main817.limsup_le_817' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.Main817.limsup_le_817
