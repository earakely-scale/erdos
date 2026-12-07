import ErdosSwarm

/-!
# Check: Erdős #494, a `k`-set is not determined by its `k`-sums (Kruyt)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/k_eq_card/CheckKEqCard.lean`
-/

open Complex

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.k_eq_card :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_card

-- The same statement, written out as in FC 494.lean.
example : ∀ k > 2, ¬Erdos494.Erdos494Unique k k :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_card

-- The definitions, unfolded.
example (k card : ℕ) : Erdos494.Erdos494Unique k card ↔
    ∀ A B : Finset ℂ, A.card = card → B.card = card →
      Erdos494.sumMultiset A k = Erdos494.sumMultiset B k → A = B := Iff.rfl

example (A : Finset ℂ) (k : ℕ) :
    Erdos494.sumMultiset A k = (A.powersetCard k).val.map fun s => s.sum id := rfl

-- The key step: the `|A|`-sums of `A` form the singleton `{∑ A}`.
example (A : Finset ℂ) : Erdos494.sumMultiset A A.card = {A.sum id} :=
  ErdosSwarm.Erdos494.sumMultiset_card A

-- The two sets at `k = 3`: `A = {1, −1, 2}` and `B = {i, −i, 2}`.
example : ErdosSwarm.Erdos494.setA 3 = {1, -1, 2} := by
  simp [ErdosSwarm.Erdos494.setA, ErdosSwarm.Erdos494.core]

example : ErdosSwarm.Erdos494.setB 3 = {I, -I, 2} := by
  simp [ErdosSwarm.Erdos494.setB, ErdosSwarm.Erdos494.core]

-- At `k = 3` they have 3 elements each, the same sum `2`, and differ.
example : (ErdosSwarm.Erdos494.setA 3).card = 3 ∧ (ErdosSwarm.Erdos494.setB 3).card = 3 :=
  ⟨ErdosSwarm.Erdos494.card_setA (by norm_num), ErdosSwarm.Erdos494.card_setB (by norm_num)⟩

example : (ErdosSwarm.Erdos494.setA 3).sum id = 2 ∧ (ErdosSwarm.Erdos494.setB 3).sum id = 2 := by
  have hA : ErdosSwarm.Erdos494.setA 3 = {1, -1, 2} := by
    simp [ErdosSwarm.Erdos494.setA, ErdosSwarm.Erdos494.core]
  have hB : ErdosSwarm.Erdos494.setB 3 = {I, -I, 2} := by
    simp [ErdosSwarm.Erdos494.setB, ErdosSwarm.Erdos494.core]
  have h1 : (1 : ℂ) ≠ -1 := fun h => by have := congrArg Complex.re h; norm_num at this
  have h2 : (1 : ℂ) ≠ 2 := fun h => by have := congrArg Complex.re h; norm_num at this
  have h3 : (-1 : ℂ) ≠ 2 := fun h => by have := congrArg Complex.re h; norm_num at this
  constructor
  · rw [hA, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3])]
    simp
  · rw [hB, Finset.sum_insert (by norm_num [Complex.ext_iff]),
      Finset.sum_insert (by simp [Complex.ext_iff])]
    simp

example : ErdosSwarm.Erdos494.setA 3 ≠ ErdosSwarm.Erdos494.setB 3 :=
  ErdosSwarm.Erdos494.setA_ne_setB 3

-- Instances `k = 3, 4, 10`, and the case `k = 2` (`{1, −1}` vs `{i, −i}`), outside the FC range.
example : ¬Erdos494.Erdos494Unique 3 3 :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_card 3 (by norm_num)
example : ¬Erdos494.Erdos494Unique 4 4 :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_card 4 (by norm_num)
example : ¬Erdos494.Erdos494Unique 10 10 :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_card 10 (by norm_num)
example : ¬Erdos494.Erdos494Unique 2 2 := ErdosSwarm.Erdos494.not_unique_self le_rfl

-- The boundary `k = 1` goes the other way: a one-point set is its own `1`-sum.
example : Erdos494.Erdos494Unique 1 1 := ErdosSwarm.Erdos494.unique_one_one

#print axioms ErdosSwarm.Results.erdos_494_variants_k_eq_card
#print axioms ErdosSwarm.Erdos494.k_eq_card
#print axioms ErdosSwarm.Erdos494.unique_one_one
