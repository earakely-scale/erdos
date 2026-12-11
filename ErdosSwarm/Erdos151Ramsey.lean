import ErdosSwarm.Erdos151
import ErdosSwarm.Erdos627RamseyThreshold

/-!
# Triangle-free Ramsey thresholds for Erdős problems 151 and 627

The independence guarantee `H(n)` of problem 151 is at least `t` exactly when
`n ≥ R(3,t)`. Since `n < R(3,H(n)+1)`, some triangle-free graph on `n`
vertices attains the guarantee. For `n ≥ 2` this graph has clique number two
and satisfies the bound `n ≤ χ(G) H(n)` used in problem 627.
-/

namespace ErdosSwarm.Erdos151

open SimpleGraph
open _root_.Erdos151 (H)
open ErdosSwarm.Erdos627 (classicalRamsey_le_iff not_cliqueFree_iff_le_cliqueNum
  card_le_chromaticNumber_mul_indepNum)

/-- Every triangle-free graph on `n` vertices has independence number at least `H(n)`. -/
theorem H_le_indepNum {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    H n ≤ G.indepNum := by
  obtain ⟨s, hs⟩ := exists_isNIndepSet_H n G hG
  exact hs.card_eq ▸ hs.isIndepSet.card_le_indepNum

/-- The triangle-free independence guarantee is the inverse threshold for `R(3,t)`. -/
theorem classicalRamsey_three_le_iff (n t : ℕ) : classicalRamsey 3 t ≤ n ↔ t ≤ H n := by
  rw [classicalRamsey_le_iff]
  constructor
  · intro h
    unfold H
    apply le_csSup
    · refine ⟨n, fun k hk => ?_⟩
      obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by decide))
      rw [← hs.card_eq]
      simpa using s.card_le_univ
    · intro G hG
      have hα := (h G).resolve_left fun hω => (not_cliqueFree_iff_le_cliqueNum G 3).2 hω hG
      have hc := (not_cliqueFree_iff_le_cliqueNum Gᶜ t).2 (by simpa only [cliqueNum_compl] using hα)
      simpa only [cliqueFree_compl, IndepSetFree, not_forall, not_not] using hc
  · intro ht G
    by_cases hG : G.CliqueFree 3
    · exact Or.inr (ht.trans (H_le_indepNum G hG))
    · exact Or.inl ((not_cliqueFree_iff_le_cliqueNum G 3).1 hG)

/-- A graph below `R(3,H(n)+1)` realizes the minimum independence number. -/
theorem exists_triangleFree_indepNum_eq_H (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.indepNum = H n := by
  have h : ¬ classicalRamsey 3 (H n + 1) ≤ n := fun h =>
    Nat.not_succ_le_self _ ((classicalRamsey_three_le_iff n _).1 h)
  rw [classicalRamsey_le_iff] at h
  simp only [not_forall, not_or, not_le, Nat.lt_succ_iff] at h
  obtain ⟨G, hω, hα⟩ := h
  have hG : G.CliqueFree 3 := by
    by_contra hc
    exact (Nat.not_succ_le_self 2) (((not_cliqueFree_iff_le_cliqueNum G 3).1 hc).trans hω)
  exact ⟨G, hG, hα.antisymm (H_le_indepNum G hG)⟩

/-- A single edge prevents the whole vertex set from being independent. -/
theorem H_lt_of_two_le {n : ℕ} (hn : 2 ≤ n) : H n < n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    cases Fin.mk.inj h
  have hfree : (edge a b).CliqueFree 3 := by
    simpa using (cliqueFree_bot (α := Fin n) (n := 2) le_rfl).sup_edge a b
  obtain ⟨s, hs⟩ := exists_isNIndepSet_H n _ hfree
  by_contra! h
  have hcard : Fintype.card (Fin n) ≤ s.card := by simpa only [Fintype.card_fin, hs.card_eq] using h
  have heq := s.eq_univ_of_card (s.card_le_univ.antisymm hcard)
  subst s
  exact hs.isIndepSet (Finset.mem_univ a) (Finset.mem_univ b) hab (by simp [edge_adj, hab])

/-- At every order at least two, an independence minimizer has an edge and gives
the chromatic lower bound on that same graph. -/
theorem exists_cliqueNum_two_indepNum_eq_H {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.indepNum = H n ∧ G.cliqueNum = 2 ∧
      n ≤ G.chromaticNumber.toNat * H n := by
  obtain ⟨G, hG, hα⟩ := exists_triangleFree_indepNum_eq_H n
  have hω : 2 ≤ G.cliqueNum := by
    by_contra! h
    have hbot := cliqueFree_two.mp (by
      by_contra hc
      exact (not_le_of_gt h) ((not_cliqueFree_iff_le_cliqueNum G 2).1 hc))
    have hi : (⊥ : SimpleGraph (Fin n)).IsIndepSet (↑(Finset.univ : Finset (Fin n))) := by
      simp [IsIndepSet, Set.Pairwise]
    have hall : n ≤ H n := by
      simpa only [Finset.card_univ, Fintype.card_fin, ← hα, hbot] using hi.card_le_indepNum
    exact (not_le_of_gt (H_lt_of_two_le hn)) hall
  exact ⟨G, hG, hα, hG.cliqueNum_le_two.antisymm hω,
    by simpa only [Fintype.card_fin, hα] using card_le_chromaticNumber_mul_indepNum G⟩

end ErdosSwarm.Erdos151
