import ErdosSwarm

/-! Both directions of the fixed-size transfer for arbitrary sample sizes. -/

open Finset ErdosSwarm.Erdos530Marginal

variable {U : Finset ℕ} {n : ℕ} {b : ℝ} {f : Finset ℕ → ℝ}

example (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) :
    bern U b (fun S => sliceMean U S.card f) = bern U b f :=
  bern_sliceMean U b f

example (hn : n ≤ U.card) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : ∀ S ⊆ U, 0 ≤ f S) (hm : ∀ S T, S ⊆ T → T ⊆ U → f S ≤ f T) :
    (b * U.card - n + 1) * sliceMean U n f ≤ ((U.card : ℝ) - n + 1) * bern U b f :=
  sliceMean_le_bern_increasing hn hb hb' hf hm

example (hn : n ≤ U.card) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : ∀ S ⊆ U, 0 ≤ f S) (hm : ∀ S T, S ⊆ T → T ⊆ U → f T ≤ f S) :
    ((n : ℝ) + 1 - b * U.card) * sliceMean U n f ≤ ((n : ℝ) + 1) * bern U b f :=
  sliceMean_le_bern_decreasing hn hb hb' hf hm

#print axioms bern_sliceMean
#print axioms sliceMean_le_bern_increasing
#print axioms sliceMean_le_bern_decreasing
