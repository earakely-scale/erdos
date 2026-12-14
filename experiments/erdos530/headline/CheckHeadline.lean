import ErdosSwarm

/-!
Headline fixture for Erdős #530: the asymptotic bounds on `ℓ(N)/√N` that are Lean-checked on main
and cited in `experiments/erdos530/NOTE.md` ("Lean-checked bounds") and in the dated update of
`experiments/erdos530/NOTES.md`. If a theorem named here changes its statement, this file stops
compiling, so the notes and Lean cannot drift apart silently. Run from the repository root with
`lake env lean -DwarningAsError=true experiments/erdos530/headline/CheckHeadline.lean`.
-/

open Filter

-- 6√7/49 ≤ liminf ℓ(N)/√N (ErdosSwarm/Erdos530Liminf.lean)
example : 6 * Real.sqrt 7 / 49 ≤
    liminf (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop :=
  ErdosSwarm.Erdos530Mono.liminf_ell_div_sqrt_ge

-- 2/(3√3) ≤ limsup ℓ(N)/√N (ErdosSwarm/Erdos530Mono.lean)
example : 2 / (3 * Real.sqrt 3) ≤
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop :=
  ErdosSwarm.Erdos530Mono.limsup_ell_div_sqrt_ge

-- limsup ℓ(N)/√N ≤ 41/50 (ErdosSwarm/Erdos530Marginal/Main82.lean)
example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 41 / 50 :=
  ErdosSwarm.Erdos530Marginal.Main82.limsup_le

-- the finite bound: (7/32)(√n − 1) ≤ |T| for a Sidon T ⊆ A, |A| = n (ErdosSwarm/Erdos530.lean)
example (A : Finset ℤ) : ∃ T ⊆ A, IsSidon (T : Set ℤ) ∧
    (7 / 32 : ℝ) * Real.sqrt A.card - 7 / 32 ≤ T.card :=
  ErdosSwarm.Erdos530.exists_sidon_subset_sqrt A

/--
info: 'ErdosSwarm.Erdos530Mono.liminf_ell_div_sqrt_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Mono.liminf_ell_div_sqrt_ge

/--
info: 'ErdosSwarm.Erdos530Mono.limsup_ell_div_sqrt_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Mono.limsup_ell_div_sqrt_ge

/--
info: 'ErdosSwarm.Erdos530Marginal.Main82.limsup_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.Main82.limsup_le
