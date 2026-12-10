import ErdosSwarm

/-! # Root-import checks for compactness of Sidon prefixes -/

open ErdosSwarm.Erdos39 Finset

example (P : ℕ → Finset ℕ → Prop) :
    (∃ A : Set ℕ, IsSidon A ∧ ∀ n, P n (positivePrefix A n)) ↔
      ∀ M, ∃ S ⊆ Icc 1 M, IsSidon (S : Set ℕ) ∧ ∀ n ≤ M, P n (S ∩ Icc 1 n) :=
  exists_isSidon_prefix_iff P

example (b : ℕ → ℕ) :
    (∃ A : Set ℕ, IsSidon A ∧ ∀ n, b n ≤ (Set.Icc 1 n ∩ A).ncard) ↔
      ∀ M, ∃ S ⊆ Icc 1 M, IsSidon (S : Set ℕ) ∧ ∀ n ≤ M, b n ≤ (S ∩ Icc 1 n).card :=
  exists_isSidon_ncard_ge_iff b

example (M : ℕ) : ∃ S ⊆ Icc 1 M, IsSidon (S : Set ℕ) ∧
    ∀ n ≤ M, (greedySidonStage n).card ≤ (S ∩ Icc 1 n).card :=
  (exists_isSidon_ncard_ge_iff _).mp
    ⟨greedySidonSet, greedySidonSet_isSidon, fun n => (greedySidonSet_count n).ge⟩ M

example : ∃ S ⊆ Icc 1 2, IsSidon (S : Set ℕ) ∧ ∀ n ≤ 2, n ≤ (S ∩ Icc 1 n).card := by
  refine ⟨Icc 1 2, Subset.rfl, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    simp only [mem_coe, mem_Icc] at ha hb hc hd
    omega
  · intro n hn
    rw [inter_eq_right.mpr (Icc_subset_Icc_right hn), Nat.card_Icc]
    omega

-- At cutoff three the bound forces all three points, and 1 + 3 = 2 + 2.
example : ¬ ∃ S ⊆ Icc 1 3, IsSidon (S : Set ℕ) ∧ ∀ n ≤ 3, n ≤ (S ∩ Icc 1 n).card := by
  rintro ⟨S, hS, hsid, hcount⟩
  have hcard := hcount 3 le_rfl
  rw [inter_eq_left.mpr hS] at hcard
  have heq : S = Icc 1 3 := eq_of_subset_of_card_le hS (by simpa using hcard)
  rw [heq] at hsid
  have h := hsid 1 (by decide) 2 (by decide) 3 (by decide) 2 (by decide) (by decide)
  omega

/-- info: 'ErdosSwarm.Erdos39.exists_isSidon_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos39.exists_isSidon_prefix_iff

/-- info: 'ErdosSwarm.Erdos39.exists_isSidon_ncard_ge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos39.exists_isSidon_ncard_ge_iff
