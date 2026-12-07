import ErdosSwarm

/-!
Fixture for Erdős #318, `erdos_318.variants.univ` (Erdős–Straus: `ℕ` has property `P₁`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Finset

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos318.erdos_318.variants.univ :=
  ErdosSwarm.Results.erdos_318_variants_univ

/-- `P₁` is FC's definition, unfolded by `rfl`. -/
example (A : Set ℕ) : Erdos318.P₁ A ↔ ∀ (f : ℕ → ℝ),
    f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
    f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
    Set.range f ⊆ {1, -1} →
    ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0 :=
  Iff.rfl

/-- The statement, written out literally. -/
example : Erdos318.P₁ Set.univ := ErdosSwarm.Results.erdos_318_variants_univ

/-- The finite step uses `1/1 = 1/2 + 1/3 + 1/6`, `1/2 = 1/3 + 1/6`, `1/3 = 1/4 + 1/12`, … ;
for instance the colouring `+` on `{1, 4, 6}` and `-` on `{2, 3, 12}` is caught by
`1/4 + 1/6 = 1/3 + 1/12` (weights `3 + 2 = 4 + 1`). -/
example : (1 / 4 + 1 / 6 : ℚ) = 1 / 3 + 1 / 12 := by norm_num

example : ∃ S : Finset (Fin 6), S.Nonempty ∧
    ∑ s ∈ S, (if ![true, false, false, true, true, false] s then ErdosSwarm.Erdos318.univWts s
      else -ErdosSwarm.Erdos318.univWts s) = 0 :=
  ErdosSwarm.Erdos318.coloring_check _ (by decide)

/-- The binary step for `u = 5 = 2^2 + 2^0` at scale `2^3`: `{5 · 2, 5 · 8}` has reciprocal
sum `1/10 + 1/40 = 1/8`. -/
example : ErdosSwarm.Erdos318.binSet 5 3 = {10, 40} := by decide

example : ∑ n ∈ ErdosSwarm.Erdos318.binSet 5 3, (1 / n : ℝ) = 1 / 2 ^ 3 :=
  ErdosSwarm.Erdos318.sum_binSet (by norm_num) (by norm_num)

example : ∑ n ∈ ({10, 40} : Finset ℕ), (1 / n : ℚ) = 1 / 8 := by
  rw [Finset.sum_pair (by norm_num)]
  norm_num

/-- A signed zero sum for a concrete nonconstant colouring, as the proof builds it:
`f = -1` at `u = 3`, `f = 1` at `v = 5`, scale `2^3`: `{3 · 4, 3 · 8}` and `{5 · 2, 5 · 8}`. -/
example : ErdosSwarm.Erdos318.binSet 3 3 = {12, 24} := by decide

example : -(1 / 12 + 1 / 24 : ℚ) + (1 / 10 + 1 / 40) = 0 := by norm_num

/-- Without a zero sum, `f (2 m) = f m`; iterated, `f (2^k m) = f m`. -/
example {f : ℕ → ℝ} (hf : ∀ n, f n = 1 ∨ f n = -1) (h0 : ErdosSwarm.Erdos318.ZeroSumFree f)
    {m : ℕ} (hm : m ≠ 0) : f (2 ^ 5 * m) = f m :=
  ErdosSwarm.Erdos318.apply_two_pow_mul hf h0 hm 5

#print axioms ErdosSwarm.Results.erdos_318_variants_univ
#print axioms ErdosSwarm.Erdos318.P₁_univ
#print axioms ErdosSwarm.Erdos318.coloring_check
