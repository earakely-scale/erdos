import ErdosSwarm

/-!
# Check: Erdős #673, `erdos_673.variants.tao`

Restates the Formal Conjectures statement through the root import, `_root_`-qualified and token
for token, closes it with the exported result, and checks the two halves separately. A small
instance: `n = 12`, `m = 2` gives `τ(6) / 2 = 2 ≤ G 12 ≤ τ(12) = 6`.
-/

open ErdosSwarm.Erdos673

example : type_of% @_root_.Erdos673.erdos_673.variants.tao :=
  ErdosSwarm.Results.erdos_673_variants_tao

-- The upstream statement, token for token (its named binders are unused here).
set_option linter.unusedVariables false in
example : ∀ (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n),
    ((n / m).divisors.card : ℝ) / m ≤ _root_.Erdos673.G n ∧
      _root_.Erdos673.G n ≤ n.divisors.card :=
  ErdosSwarm.Results.erdos_673_variants_tao

/-- The upper bound holds for every `n`, including `n = 0`. -/
example (n : ℕ) : _root_.Erdos673.G n ≤ n.divisors.card := G_le_card_divisors n

/-- The lower bound. -/
example {n m : ℕ} (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ _root_.Erdos673.G n :=
  card_divisors_div_le_G hn hm hmn

/-- The instance `n = 12`, `m = 2`. -/
example : (2 : ℝ) ≤ _root_.Erdos673.G 12 ∧ _root_.Erdos673.G 12 ≤ 6 := by
  have h := ErdosSwarm.Results.erdos_673_variants_tao 12 2 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (12 / 2 : ℕ).divisors.card = 4 := by decide
  have h12 : (12 : ℕ).divisors.card = 6 := by decide
  rw [h6, h12] at h
  norm_num at h
  exact h

#print axioms ErdosSwarm.Results.erdos_673_variants_tao
#print axioms G_le_card_divisors
#print axioms card_divisors_div_le_G
