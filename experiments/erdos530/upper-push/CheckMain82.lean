import ErdosSwarm

/-! Check the root export `Main82` of the Erdős #530 squared-marginal plan through the root:
`ℓ(N) < (41/50)√N` for every `N ≥ 2^1024`, and `limsup ℓ(N)/√N ≤ 41/50`. -/

open Filter

-- `visible_gap_82`, statement verbatim, from the root export.
example : ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (41 / 50) * Real.sqrt N :=
  ErdosSwarm.Erdos530Marginal.Main82.visible_gap_82

-- `limsup_le`, statement verbatim, from the root export.
example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 41 / 50 :=
  ErdosSwarm.Erdos530Marginal.Main82.limsup_le

-- The instance at the threshold `N = 2^1024`, where `√N = 2^512`.
example : (Erdos530FC.ell (2 ^ 1024) : ℝ) < (41 / 50) * 2 ^ 512 := by
  have h := ErdosSwarm.Erdos530Marginal.Main82.visible_gap_82 (2 ^ 1024) le_rfl
  have hs : Real.sqrt ((2 ^ 1024 : ℕ) : ℝ) = 2 ^ 512 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul]
    exact Real.sqrt_sq (by positivity)
  rwa [hs] at h

-- The new coefficient improves `Erdos530Limsup`'s best unconditional limsup bound `93/100`.
example : (41 / 50 : ℝ) < 93 / 100 := by norm_num

/-- info: 'ErdosSwarm.Erdos530Marginal.Main82.visible_gap_82' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.Main82.visible_gap_82

/-- info: 'ErdosSwarm.Erdos530Marginal.Main82.limsup_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.Main82.limsup_le
