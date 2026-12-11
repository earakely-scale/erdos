import ErdosSwarm

/-!
# Checks for the conditional Erdős #627 1961 bound

The quantified implication from `R(3,t) ≥ A t² / (log t)²` (eventually) to the FC statement
`erdos_627.variants.erdos_1961`, restated literally and through `type_of%`. Then the pointwise
bounds at the boundary `t = n = 2`: `R(3,2) > 2` (the single edge `⊤` on `Fin 2` has no triangle
and no independent pair), so the lemmas give a graph on `Fin 2` with clique number `2`,
independence number `1` and `2 ≤ χ · 2`. Last, the axiom lists.
-/

open SimpleGraph RamseyNumbers Filter ErdosSwarm.Erdos627

/-- The quantified implication, with the FC conclusion written out. -/
example (h : ∃ A : ℝ, 0 < A ∧
      ∀ᶠ t : ℕ in atTop, A * (t : ℝ) ^ 2 / (Real.log t) ^ 2 ≤ (classicalRamsey 3 t : ℝ)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      G.cliqueNum = 2 ∧
        c * Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) :=
  erdos_1961_of_classicalRamsey_three h

/-- The same implication with the FC statement taken by `type_of%`. -/
example : (∃ A : ℝ, 0 < A ∧
      ∀ᶠ t : ℕ in atTop, A * (t : ℝ) ^ 2 / (Real.log t) ^ 2 ≤ (classicalRamsey 3 t : ℝ)) →
    type_of% @_root_.Erdos627.erdos_627.variants.erdos_1961 :=
  erdos_1961_of_classicalRamsey_three

/-- `R(3,2) > 2`: on `Fin 2` the complete graph has no triangle and its complement is empty. -/
theorem two_lt_classicalRamsey_three_two : 2 < classicalRamsey 3 2 := by
  by_contra h
  have h2 := (classicalRamsey_le_iff 3 2 2).1 (not_lt.1 h) ⊤
  rw [← not_cliqueFree_iff_le_cliqueNum, ← cliqueNum_compl, ← not_cliqueFree_iff_le_cliqueNum,
    compl_top, cliqueFree_two] at h2
  exact h2.elim (fun h3 => h3 (cliqueFree_of_card_lt (by simp))) (fun h4 => h4 rfl)

/-- Boundary `t = n = 2` of the first pointwise lemma: clique number `2`, independence number `1`. -/
example : ∃ G : SimpleGraph (Fin 2), G.cliqueNum = 2 ∧ G.indepNum = 1 := by
  obtain ⟨G, hω, hα⟩ := exists_cliqueNum_two_indepNum_lt two_lt_classicalRamsey_three_two le_rfl
  refine ⟨G, hω, le_antisymm (by omega) ?_⟩
  have h := card_le_chromaticNumber_mul_indepNum G
  rw [Fintype.card_fin] at h
  by_contra h0
  have : G.indepNum = 0 := by omega
  rw [this, mul_zero] at h
  omega

/-- Boundary `t = n = 2` of the pointwise chromatic bound `n ≤ χ · t`. -/
example : ∃ G : SimpleGraph (Fin 2), G.cliqueNum = 2 ∧ 2 ≤ G.chromaticNumber.toNat * 2 :=
  exists_cliqueNum_two_card_le_mul two_lt_classicalRamsey_three_two le_rfl

/-- The hypothesis `t ≤ n` is needed for clique number `2`: on `Fin 1` every graph is empty. -/
example (G : SimpleGraph (Fin 1)) : G.cliqueNum ≠ 2 := fun h =>
  (not_cliqueFree_iff_le_cliqueNum G 2).2 h.ge (cliqueFree_of_card_lt (by simp))

/--
info: 'ErdosSwarm.Erdos627.erdos_1961_of_classicalRamsey_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms erdos_1961_of_classicalRamsey_three

/--
info: 'ErdosSwarm.Erdos627.exists_cliqueNum_two_card_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_cliqueNum_two_card_le_mul

/--
info: 'ErdosSwarm.Erdos627.exists_cliqueNum_two_indepNum_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_cliqueNum_two_indepNum_lt

/-- info: 'two_lt_classicalRamsey_three_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_lt_classicalRamsey_three_two
