import ErdosSwarm

/-! # Root-import checks for the finite Sidon prefix estimates -/

open Finset ErdosSwarm.Erdos39

example (A : Set ℕ) (hA : IsSidon A) (L q : ℕ) :
    ∑ i ∈ range q, (A ∩ Set.Ioc (i * L) ((i + 1) * L)).ncard ^ 2 ≤
      2 * (L - 1) + (A ∩ Set.Icc 1 (q * L)).ncard :=
  sum_sq_block_counts_le A hA L q

example (A : Set ℕ) (hA : IsSidon A) (m : ℕ) :
    ∃ j ≤ m, (m + 1) * (A ∩ Set.Icc 1 (4 ^ (m + j))).ncard ^ 2 ≤ 16 * 4 ^ (m + j) :=
  exists_sparse_pow_four_prefix A hA m

-- Zero block length, arbitrarily many blocks.
example (A : Set ℕ) (hA : IsSidon A) (q : ℕ) :
    ∑ _i ∈ range q, (A ∩ Set.Ioc 0 0).ncard ^ 2 ≤ 0 := calc
  _ ≤ 2 * (0 - 1) + (A ∩ Set.Icc 1 (q * 0)).ncard := sum_sq_block_counts_le A hA 0 q
  _ = 0 := by simp

-- No blocks, arbitrary block length.
example (A : Set ℕ) (hA : IsSidon A) (L : ℕ) :
    ∑ i ∈ range 0, (A ∩ Set.Ioc (i * L) ((i + 1) * L)).ncard ^ 2 ≤ 2 * (L - 1) := calc
  _ ≤ 2 * (L - 1) + (A ∩ Set.Icc 1 (0 * L)).ncard := sum_sq_block_counts_le A hA L 0
  _ = _ := by simp

example (m : ℕ) :
    ∃ j ≤ m, (m + 1) * ((∅ : Set ℕ) ∩ Set.Icc 1 (4 ^ (m + j))).ncard ^ 2 ≤ 16 * 4 ^ (m + j) :=
  exists_sparse_pow_four_prefix ∅ (by simp [IsSidon]) m

-- At depth zero, the only endpoint is 1.
example (A : Set ℕ) (hA : IsSidon A) : (A ∩ Set.Icc 1 1).ncard ^ 2 ≤ 16 := by
  obtain ⟨j, hj, h⟩ := exists_sparse_pow_four_prefix A hA 0
  obtain rfl := Nat.eq_zero_of_le_zero hj
  simpa using h

-- The two occupied blocks have positive differences 1 and 2, saturating the block estimate.
private def sample : Finset ℕ := {1, 2, 7, 9}

example : IsSidon (sample : Set ℕ) := by decide

example :
    (∑ i ∈ range 3, ((sample : Set ℕ) ∩ Set.Ioc (i * 3) ((i + 1) * 3)).ncard ^ 2) = 8 ∧
      2 * (3 - 1) + ((sample : Set ℕ) ∩ Set.Icc 1 9).ncard = 8 := by
  have hc (p : ℕ → Prop) [DecidablePred p] :
      ((sample : Set ℕ) ∩ {x | p x}).ncard = (sample.filter p).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  change (∑ i ∈ range 3, ((sample : Set ℕ) ∩ {x | i * 3 < x ∧ x ≤ (i + 1) * 3}).ncard ^ 2) = 8 ∧
    2 * (3 - 1) + ((sample : Set ℕ) ∩ {x | 1 ≤ x ∧ x ≤ 9}).ncard = 8
  simp_rw [hc]
  decide

#print axioms ErdosSwarm.Erdos39.sum_sq_block_counts_le
#print axioms ErdosSwarm.Erdos39.exists_sparse_pow_four_prefix
