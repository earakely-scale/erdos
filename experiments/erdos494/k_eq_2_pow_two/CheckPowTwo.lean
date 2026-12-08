import ErdosSwarm

/-!
# Check: Erdős #494, Selfridge–Straus for `k = 2` fails when `|A| = 2^l`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/k_eq_2_pow_two/CheckPowTwo.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.k_eq_2_card_pow_two :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_2_card_pow_two

-- The same statement, written out as in FC 494.lean.
example : ∀ card : ℕ, (∃ l : ℕ, card = 2 ^ l) → ¬Erdos494.Erdos494Unique 2 card :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_2_card_pow_two

-- The module theorem, restated.
example (l : ℕ) : ¬Erdos494.Erdos494Unique 2 (2 ^ l) :=
  ErdosSwarm.Erdos494.PowTwo.card_pow_two_not_unique l

-- Specialization at `l = 0`: one-element sets (no pair sums at all) are not determined.
example : ¬Erdos494.Erdos494Unique 2 1 :=
  ErdosSwarm.Erdos494.PowTwo.card_pow_two_not_unique 0

-- Specialization at `l = 2`: four-element sets are not determined by their six pair sums.
example : ¬Erdos494.Erdos494Unique 2 4 :=
  ErdosSwarm.Erdos494.PowTwo.card_pow_two_not_unique 2

-- The Thue–Morse pairs at `l = 1` and `l = 2`, as multisets of naturals.
example : ErdosSwarm.Erdos494.PowTwo.tm 1 = ({0, 3}, {1, 2}) := by decide
example : ErdosSwarm.Erdos494.PowTwo.tm 2 = ({0, 3, 6, 5}, {1, 2, 4, 7}) := by decide

/-- The `l = 1` pair, by hand: `{0, 3}` and `{1, 2}` both have pair-sum multiset `{3}`. -/
theorem sumMultiset_pair (x y : ℂ) (hxy : x ≠ y) :
    Erdos494.sumMultiset {x, y} 2 = {x + y} := by
  have hc : ({x, y} : Finset ℂ).card = 2 := Finset.card_pair hxy
  rw [Erdos494.sumMultiset, ← hc, Finset.powersetCard_self]
  simp [Finset.sum_pair hxy]

example : Erdos494.sumMultiset ({0, 3} : Finset ℂ) 2 = {3} := by
  rw [sumMultiset_pair _ _ (by norm_num)]
  norm_num

example : Erdos494.sumMultiset ({1, 2} : Finset ℂ) 2 = {3} := by
  rw [sumMultiset_pair _ _ (by norm_num)]
  norm_num

example : ({0, 3} : Finset ℂ) ≠ {1, 2} := by
  intro h
  have : (0 : ℂ) ∈ ({1, 2} : Finset ℂ) := h ▸ by simp
  norm_num at this

-- So the `l = 1` pair alone already refutes uniqueness for two-element sets.
example : ¬Erdos494.Erdos494Unique 2 2 := by
  intro h
  have := h {0, 3} {1, 2} (Finset.card_pair (by norm_num)) (Finset.card_pair (by norm_num))
    (by rw [sumMultiset_pair _ _ (by norm_num), sumMultiset_pair _ _ (by norm_num)]; norm_num)
  have h0 : (0 : ℂ) ∈ ({1, 2} : Finset ℂ) := this ▸ by simp
  norm_num at h0

#print axioms ErdosSwarm.Results.erdos_494_variants_k_eq_2_card_pow_two
#print axioms ErdosSwarm.Erdos494.PowTwo.card_pow_two_not_unique
