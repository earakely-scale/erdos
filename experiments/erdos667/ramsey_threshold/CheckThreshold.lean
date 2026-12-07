import ErdosSwarm

/-!
# Finite Ramsey thresholds for Erdős problem 667
-/

open SimpleGraph _root_.Erdos667 ErdosSwarm.Erdos667

example {p n : ℕ} (G : SimpleGraph (Fin n)) :
    LocallyDense p 1 G ↔ G.indepNum < p :=
  locallyDense_one_iff_indepNum_lt G

example (p q m n : ℕ) : m ≤ H p q n ↔ m ≤ n ∧
    ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m :=
  le_H_iff

example (p m n : ℕ) : m ≤ H p 1 n ↔ m ≤ n ∧ classicalRamsey m p ≤ n :=
  le_H_one_iff

example {p m n : ℕ} (hp : 2 ≤ p) : m ≤ H p 1 n ↔ classicalRamsey m p ≤ n :=
  le_H_one_iff_classicalRamsey_le hp

-- At p = 0 the empty vertex set makes the density requirement impossible in every graph.
example (n : ℕ) : H 0 1 n = n := by
  refine le_antisymm (H_le 0 1 n) (le_H_iff.2 ⟨le_rfl, ?_⟩)
  intro G hG
  exact (Nat.not_lt_zero _ ((locallyDense_one_iff_indepNum_lt G).1 hG)).elim

-- With fewer than p vertices there is no p-set to test, even when an edge is required.
example {p n : ℕ} (G : SimpleGraph (Fin n)) (hn : n < p) : LocallyDense p 1 G := by
  intro s hs
  have hsn : s.card ≤ n := by simpa using s.card_le_univ
  omega

-- At p = 1 the Ramsey condition alone can hold for a clique larger than the host.
example (n : ℕ) : classicalRamsey (n + 2) 1 ≤ n + 1 ∧ H 1 1 (n + 1) = n + 1 := by
  have hR (m : ℕ) : classicalRamsey m 1 ≤ n + 1 := by
    apply (ErdosSwarm.Erdos627.classicalRamsey_le_iff _ _ _).2
    intro G
    right
    have hs : G.IsIndepSet (↑({0} : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by simp
    simpa using hs.card_le_indepNum
  exact ⟨hR _, le_antisymm (H_le _ _ _) (le_H_one_iff.2 ⟨le_rfl, hR _⟩)⟩

example (p : ℕ) : H p 1 0 = 0 :=
  Nat.eq_zero_of_le_zero (H_le p 1 0)

-- The binomial Ramsey bound gives a triangle on six vertices. The five-cycle shows sharpness.
private theorem ramsey_three_three_le_six : classicalRamsey 3 3 ≤ 6 := by
  apply (ErdosSwarm.Erdos627.classicalRamsey_le_iff _ _ _).2
  intro G
  by_cases h : 3 ≤ G.cliqueNum
  · exact Or.inl h
  · exact Or.inr (ErdosSwarm.Erdos627.indepNum_ge_of_cliqueNum_le G
      (by omega : G.cliqueNum ≤ 2) (t := 2) (by decide))

example : 3 ≤ H 3 1 6 := (le_H_one_iff_classicalRamsey_le (by decide)).2 ramsey_three_three_le_six

example : H 3 1 5 < 3 := by
  have hω : (cycleGraph 5).CliqueFree 3 := by
    unfold CliqueFree
    decide
  have hα : (cycleGraph 5)ᶜ.CliqueFree 3 := by
    unfold CliqueFree
    decide
  apply lt_of_not_ge
  intro h
  have hR := (le_H_one_iff.1 h).2
  rcases (ErdosSwarm.Erdos627.classicalRamsey_le_iff _ _ _).1 hR (cycleGraph 5) with hcl | hind
  · exact (ErdosSwarm.Erdos627.not_cliqueFree_iff_le_cliqueNum _ _).2 hcl hω
  · rw [← cliqueNum_compl] at hind
    exact (ErdosSwarm.Erdos627.not_cliqueFree_iff_le_cliqueNum _ _).2 hind hα

#print axioms ErdosSwarm.Erdos667.locallyDense_one_iff_indepNum_lt
#print axioms ErdosSwarm.Erdos667.le_H_iff
#print axioms ErdosSwarm.Erdos667.le_H_one_iff
#print axioms ErdosSwarm.Erdos667.le_H_one_iff_classicalRamsey_le
