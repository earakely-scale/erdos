import ErdosSwarm

/-!
# Affine spans and exceptional tuples in digit boxes

The affine-span examples use the prime 53. The finite counts include every
ordered tuple, including those with repeated rows.
-/

namespace CheckDigitTuple

open ErdosSwarm.Erdos530DigitTuple Finset Filter

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

private def pair : Fin 2 → Fin 4 → Fin 8 :=
  ![![1, 0, 7, 0], ![0, 1, 0, 7]]

example : AffineIndependent (ZMod 53) (fun i => modRow 53 (pair i)) :=
  affineIndependent_of_hasAxisColumns (by decide : HasAxisColumns pair)

example (x : Fin 4 → ZMod 53) (hx : ∀ c, (x c).val < 8) :
    x ∈ affineSpan (ZMod 53) (Set.range fun i => modRow 53 (pair i)) ↔
      x = modRow 53 (pair 0) ∨ x = modRow 53 (pair 1) := by
  rw [mem_affineSpan_iff_of_hasAxisColumns (by decide) (by decide)
    (by decide : HasAxisColumns pair) hx]
  simp [Set.mem_range, Fin.exists_fin_two, eq_comm]

private def segment : Fin 2 → Fin 1 → Fin 8 := ![fun _ => 0, fun _ => 1]

-- The line through 0 and 1 also contains the digit 2.
example : ¬ HasAxisColumns segment ∧
    (fun _ : Fin 1 => (2 : ZMod 53)) ∈ affineSpan (ZMod 53) (Set.range fun i => modRow 53 (segment i)) ∧
    (fun _ : Fin 1 => (2 : ZMod 53)) ∉ Set.range (fun i => modRow 53 (segment i)) := by
  refine ⟨by decide, ?_, ?_⟩
  · have hw : ∑ i, (![-1, 2] : Fin 2 → ZMod 53) i = 1 := by decide
    apply (mem_affineSpan_iff_eq_affineCombination (ZMod 53) (Fin 1 → ZMod 53)).2
    refine ⟨univ, ![-1, 2], hw, ?_⟩
    rw [affineCombination_eq_linear_combination _ _ _ hw]
    decide
  · change ¬ ∃ i, modRow 53 (segment i) = (fun _ : Fin 1 => (2 : ZMod 53))
    decide

-- Of the 64 single rows in two coordinates, only (1,7) and (7,1) contain both columns.
example : (exceptionalTuples 1 (univ : Finset (Fin 2 → Fin 8))).card = 62 := by decide +kernel

-- The four ordered pairs in this two-point sample include two exceptional diagonals.
example : (Fintype.piFinset fun _ : Fin 2 => ({pair 0, pair 1} : Finset (Fin 4 → Fin 8))).card = 4 ∧
    (exceptionalTuples 2 {pair 0, pair 1}).card = 2 := by decide +kernel

example (k r : ℕ) (X : Finset (Fin r → Fin 8)) (hX : 8 ^ r ≤ (49 * r + 1) * X.card) :
    (exceptionalTuples k X).card / (X.card : ℝ) ^ k ≤
      2 * k * (49 * (r : ℝ) + 1) ^ k * (1 - 1 / (8 : ℝ) ^ k) ^ r := by
  exact_mod_cast exceptional_fraction_le k _ X hX

example (k : ℕ) : Tendsto (fun r : ℕ => 2 * k * (49 * (r : ℝ) + 1) ^ k *
    (1 - 1 / (8 : ℝ) ^ k) ^ r) atTop (nhds 0) := by
  simpa using tendsto_exceptional_fraction_bound k 49 1 1

example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ X : Finset (Fin r → Fin 8), 8 ^ r ≤ (49 * r + 1) * X.card →
      (exceptionalTuples k X).card / (X.card : ℝ) ^ k < ε := by
  simpa using eventually_exceptional_fraction_lt k 49 1 1 hε

-- The choice of a maximizing level may vary with the dimension.
example (k : ℕ) (t : ℕ → ℕ) (hmax : ∀ r s, (ErdosSwarm.Erdos530DigitLevel.digitLevel r s).card ≤
      (ErdosSwarm.Erdos530DigitLevel.digitLevel r (t r)).card) :
    Tendsto (fun r => (exceptionalTuples k (levelRows r (t r))).card /
      ((levelRows r (t r)).card : ℝ) ^ k) atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun r => ha.trans_le (by positivity)
  · intro b hb
    filter_upwards [eventually_exceptional_fraction_lt_of_max_digitLevel k hb] with r hr
    exact hr (t r) (hmax r)

end CheckDigitTuple
