import ErdosSwarm

/-!
Fixture for Erdős #1134 (Crampin–Hilton): the smallest set `A` containing `1` and closed under
`x ↦ 2x + 1`, `x ↦ 3x + 1`, `x ↦ 6x + 1` satisfies `|A ∩ [0, X]| ≤ C X^{19/20}`, so it does not
have positive lower density. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos1134.erdos_1134 :=
  ErdosSwarm.Results.erdos_1134

example : type_of% @_root_.Erdos1134.erdos_1134 :=
  ErdosSwarm.Erdos1134.erdos_1134

example : type_of% @_root_.Erdos1134.erdos_1134.variants.sublinear :=
  ErdosSwarm.Results.erdos_1134_variants_sublinear

example : type_of% @_root_.Erdos1134.erdos_1134.variants.sublinear :=
  ErdosSwarm.Erdos1134.sublinear

namespace Erdos1134

-- the FC statements, token for token (FC 1134.lean:70, 77-78, inside `namespace Erdos1134`;
-- FC opens nothing)
example : ¬ 0 < A.lowerDensity :=
  ErdosSwarm.Results.erdos_1134

example :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ((A ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ (19 / 20 : ℝ) :=
  ErdosSwarm.Results.erdos_1134_variants_sublinear

end Erdos1134

open ErdosSwarm.Erdos1134

-- Crampin–Hilton's identity `h (f x) = f (f (g x))`
example (x : ℕ) : 6 * (2 * x + 1) + 1 = 2 * (2 * (3 * x + 1) + 1) + 1 := by ring

-- the explicit constant
example (X : ℕ) :
    ((Erdos1134.A ∩ Set.Iic X).ncard : ℝ) ≤ 20 * (19 / 9) * (X : ℝ) ^ (19 / 20 : ℝ) :=
  ncard_A_inter_Iic_le X

-- an instance: `3 = f 1` and `4 = g 1` lie in `A`, and both have the normal form `f^j b`
example : 3 ∈ Erdos1134.A ∧ 4 ∈ Erdos1134.A := by
  constructor <;> intro S hS
  · exact (hS.2 1 hS.1).1
  · exact (hS.2 1 hS.1).2.1
example : 3 ∈ T ∧ 4 ∈ T :=
  ⟨⟨1, 1, InB.one, by norm_num⟩, ⟨0, 4, by simpa using InB.block 0 1 InB.one, by norm_num⟩⟩

-- the block sum at `σ = 19/20` is below `1`
example : ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ * ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ +
    ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ * (1 / (1 - ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹)) < 1 :=
  blockSum_le.trans_lt (by norm_num)

-- the recursion `cntB X ≤ 1 + cntB (X / 6) + ∑ k ≤ X, cntB (X / (3·2^k))` at `X = 10`
example : cntB 10 ≤ 1 + cntB 1 + ∑ k ∈ Finset.range 11, cntB (10 / (3 * 2 ^ k)) := cntB_le 10

/--
info: 'ErdosSwarm.Results.erdos_1134' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1134

/--
info: 'ErdosSwarm.Results.erdos_1134_variants_sublinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1134_variants_sublinear
