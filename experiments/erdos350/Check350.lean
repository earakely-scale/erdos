import ErdosSwarm

/-!
# Check: Erdős #350, `erdos_350` and `erdos_350.variants.strengthening`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos350/Check350.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos350.erdos_350 := ErdosSwarm.Results.erdos_350

example : type_of% @_root_.Erdos350.erdos_350.variants.strengthening :=
  ErdosSwarm.Results.erdos_350_variants_strengthening

-- The same statements, written out token for token as in FC 350.lean.
section Literal

namespace Erdos350

example (A : Finset ℕ) (hA : DecidableDistinctSubsetSums A) :
    ∑ n ∈ A, (1 / n : ℝ) < 2 :=
  ErdosSwarm.Results.erdos_350 A hA

example (A : Finset ℕ) (hA : DecidableDistinctSubsetSums A)
    (s : ℝ) (hs : 0 < s) : ∑ n ∈ A, (1 / n : ℝ)^s < 1 / (1 - 2^(-s)) :=
  ErdosSwarm.Results.erdos_350_variants_strengthening A hA s hs

end Erdos350

end Literal

section Cases

open ErdosSwarm.Erdos350

-- `A = {1, 2, 4, 8}` has distinct subset sums, and Ryavec's bound `2 - 2 / 2 ^ #A` is attained.
example : Erdos350.DecidableDistinctSubsetSums ({1, 2, 4, 8} : Finset ℕ) := by
  rw [Erdos350.DecidableDistinctSubsetSums, Finset.DecidableDistinctSubsetSums]; decide +kernel

example : ∑ n ∈ ({1, 2, 4, 8} : Finset ℕ), (1 / n : ℝ) = 15 / 8 := by
  norm_num [Finset.sum_insert]

example : (15 / 8 : ℝ) = 2 - 2 ^ (1 - 4 : ℤ) := by norm_num

example : ∑ n ∈ ({1, 2, 4, 8} : Finset ℕ), (1 / n : ℝ) < 2 :=
  ErdosSwarm.Results.erdos_350 _ (by
    rw [Erdos350.DecidableDistinctSubsetSums, Finset.DecidableDistinctSubsetSums]; decide +kernel)

example (A : Finset ℕ) (hA : A.DecidableDistinctSubsetSums) :
    ∑ a ∈ A, (1 / a : ℝ) ≤ 2 - 2 / 2 ^ A.card := by
  simpa using sum_inv_add_le A hA 0 le_rfl (by intro x _; simp)

-- The counting step: `2 ^ #A ≤ ∑ A + 1`.
example (A : Finset ℕ) (hA : A.DecidableDistinctSubsetSums) : 2 ^ A.card ≤ A.sum id + 1 :=
  two_pow_card_le hA

-- At `s = 1` the strengthening is `erdos_350` again: `1 / (1 - 2 ^ (-1)) = 2`.
example (A : Finset ℕ) (hA : Erdos350.DecidableDistinctSubsetSums A) :
    ∑ n ∈ A, (1 / n : ℝ) < 2 := by
  have h := ErdosSwarm.Results.erdos_350_variants_strengthening A hA 1 one_pos
  simp only [Real.rpow_one] at h
  have h2 : (1 : ℝ) / (1 - 2 ^ (-1 : ℝ)) = 2 := by
    rw [Real.rpow_neg_one]; norm_num
  rwa [h2] at h

end Cases

/--
info: 'ErdosSwarm.Results.erdos_350' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_350

/--
info: 'ErdosSwarm.Results.erdos_350_variants_strengthening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_350_variants_strengthening
