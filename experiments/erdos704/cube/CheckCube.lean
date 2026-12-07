import ErdosSwarm

/-!
# Check: Erdős #704, `erdos_704.variants.cube_colouring`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos704/cube/CheckCube.lean`
-/

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos704.erdos_704.variants.cube_colouring :=
  ErdosSwarm.Results.erdos_704_variants_cube_colouring

-- The same statement, written out token for token as in FC (lines 91-93 of 704.lean), with
-- `open Erdos704` so that `unitDistanceGraph` is FC's `Erdos704.unitDistanceGraph`.
open Erdos704 in
example :
    ∀ n : ℕ, ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧
      (k : ℝ) ≤ (2 + Real.sqrt n) ^ n :=
  ErdosSwarm.Results.erdos_704_variants_cube_colouring

-- The module theorem is the Results export.
example : ∀ n : ℕ, ∃ k : ℕ, (_root_.Erdos704.unitDistanceGraph n).Colorable k ∧
    (k : ℝ) ≤ (2 + Real.sqrt n) ^ n :=
  ErdosSwarm.Erdos704.cube_colouring

-- Corollary: `χ(G_n)` is finite for every `n`.
example (n : ℕ) : (_root_.Erdos704.unitDistanceGraph n).chromaticNumber ≠ ⊤ := by
  obtain ⟨k, hk, -⟩ := ErdosSwarm.Erdos704.cube_colouring n
  exact SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨k, hk⟩

-- Instance `n = 4`: `√4 = 2`, so `G_4` is `4⁴ = 256`-colourable.
example : (_root_.Erdos704.unitDistanceGraph 4).Colorable 256 := by
  obtain ⟨k, hk, hle⟩ := ErdosSwarm.Erdos704.cube_colouring 4
  have hs : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at hle
  have hk256 : k ≤ 256 := by norm_num at hle; exact_mod_cast hle
  exact hk.mono hk256

-- Instance `n = 1`: `G_1` is `3`-colourable.
example : (_root_.Erdos704.unitDistanceGraph 1).Colorable 3 := by
  obtain ⟨k, hk, hle⟩ := ErdosSwarm.Erdos704.cube_colouring 1
  have hk3 : k ≤ 3 := by norm_num at hle; exact_mod_cast hle
  exact hk.mono hk3

-- The two cases of the proof, one coordinate each.
example (x y : EuclideanSpace ℝ (Fin 3))
    (h : ∀ i, ⌊√(3 : ℕ) * x.ofLp i⌋ = ⌊√(3 : ℕ) * y.ofLp i⌋) : dist x y < 1 :=
  ErdosSwarm.Erdos704.dist_lt_one_of_floor_eq (by norm_num) x y h
example (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x.ofLp i - y.ofLp i| ≤ dist x y := by
  simpa [Real.dist_eq] using ErdosSwarm.Erdos704.dist_apply_le x y i

#print axioms ErdosSwarm.Results.erdos_704_variants_cube_colouring
#print axioms ErdosSwarm.Erdos704.cube_colouring
