import ErdosSwarm

/-!
# Check: Erdős #494, Selfridge–Straus for `k = 2`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/k_eq_2/CheckKEq2.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.k_eq_2_card_not_pow_two :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_2_card_not_pow_two

-- The same statement, written out as in FC 494.lean.
example : ∀ card : ℕ, (∀ l : ℕ, card ≠ 2 ^ l) → Erdos494.Erdos494Unique 2 card :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_2_card_not_pow_two

-- The module theorem, restated.
example {n : ℕ} (hn : ∀ l : ℕ, n ≠ 2 ^ l) {A B : Finset ℂ} (hA : A.card = n) (hB : B.card = n)
    (h : Erdos494.sumMultiset A 2 = Erdos494.sumMultiset B 2) : A = B :=
  ErdosSwarm.Erdos494.eq_of_sumMultiset_two_eq hn hA hB h

/-- `3` is not a power of two. -/
theorem three_ne_two_pow (l : ℕ) : 3 ≠ 2 ^ l := by
  intro h
  rcases l with _ | _ | l
  · norm_num at h
  · norm_num at h
  · have : 4 ∣ 2 ^ (l + 2) := ⟨2 ^ l, by ring⟩
    omega

-- Specialization at `n = 3`: two 3-sets with the same three pair sums are equal.
example (A B : Finset ℂ) (hA : A.card = 3) (hB : B.card = 3)
    (h : Erdos494.sumMultiset A 2 = Erdos494.sumMultiset B 2) : A = B :=
  ErdosSwarm.Erdos494.eq_of_sumMultiset_two_eq three_ne_two_pow hA hB h

-- The key identity: twice the `t`-th power sum of the pair sums.
example (A : Finset ℂ) (t : ℕ) :
    2 * ∑ s ∈ A.powersetCard 2, (s.sum id) ^ t =
      ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ t - ∑ a ∈ A, (2 * a) ^ t :=
  ErdosSwarm.Erdos494.two_mul_sum_pairs_pow A t

-- Equal power sums give equal sets.
example (A B : Finset ℂ) (h : ∀ t, ErdosSwarm.Erdos494.psum A t = ErdosSwarm.Erdos494.psum B t) :
    A = B :=
  ErdosSwarm.Erdos494.eq_of_psum_eq h

#print axioms ErdosSwarm.Results.erdos_494_variants_k_eq_2_card_not_pow_two
#print axioms ErdosSwarm.Erdos494.eq_of_sumMultiset_two_eq
