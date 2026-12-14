import ErdosSwarm

/-!
# Check: Erdős #782 (ii), Hilbert cubes of dimension at most 3 in the squares

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos782/hilbert-cubes/CheckHilbertCubes.lean`
-/

namespace ErdosSwarm.Erdos782HilbertCubes

-- The eight points of `4 + {0, 4485} + {0, 7392} + {0, 20160}`.
example : (4 : ℤ) = 2 ^ 2 ∧ (4 : ℤ) + 4485 = 67 ^ 2 ∧ (4 : ℤ) + 7392 = 86 ^ 2 ∧
    (4 : ℤ) + 20160 = 142 ^ 2 ∧ (4 : ℤ) + 4485 + 7392 = 109 ^ 2 ∧
    (4 : ℤ) + 4485 + 20160 = 157 ^ 2 ∧ (4 : ℤ) + 7392 + 20160 = 166 ^ 2 ∧
    (4 : ℤ) + 4485 + 7392 + 20160 = 179 ^ 2 := by
  norm_num

example : gens = ![4485, 7392, 20160] := rfl

example : _root_.Erdos782.hilbertCube 4 ![(4485 : ℤ), 7392, 20160] ⊆ {n : ℤ | IsSquare n} :=
  hilbertCube_four_squares

-- The body of FC's `erdos_782.parts.ii`, written out, for every `d ≤ 3`.
example : ∀ d ≤ 3, ∃ (a : ℤ) (b : Fin d → ℤ),
    (∀ i, b i ≠ 0) ∧ _root_.Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  erdos_782_parts_ii_le_three

-- With FC's `dietmann_elsholtz` side conditions: `a₀ ≥ 0`, distinct positive generators.
example (d : ℕ) (hd : d ≤ 3) : ∃ (a : ℤ) (b : Fin d → ℤ), 0 ≤ a ∧ Function.Injective b ∧
    (∀ i, 0 < b i) ∧ _root_.Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  exists_hilbertCube_le_three d hd

/-- info: 'ErdosSwarm.Erdos782HilbertCubes.erdos_782_parts_ii_le_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_782_parts_ii_le_three

/-- info: 'ErdosSwarm.Erdos782HilbertCubes.exists_hilbertCube_le_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_hilbertCube_le_three

end ErdosSwarm.Erdos782HilbertCubes
