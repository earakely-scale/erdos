import ErdosSwarm.Erdos627
import FormalConjectures.Wikipedia.RamseyNumbers

/-!
# Finite Ramsey thresholds for Erdős Problem 627

At and above `R(s,t)`, every graph has a clique of size `s` or an independent
set of size `t`. Below `R(k+1,k+1)`, a graph avoiding both gives the lower
bound `f(n) ≥ n/k²` for the maximum chromatic-to-clique ratio.
-/

namespace ErdosSwarm.Erdos627

open SimpleGraph RamseyNumbers

/-- A finite graph contains a clique of size `k` exactly when its clique number is at least `k`. -/
theorem not_cliqueFree_iff_le_cliqueNum {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ¬ G.CliqueFree k ↔ k ≤ G.cliqueNum := by
  classical
  constructor
  · intro h
    obtain ⟨u, hu⟩ : ∃ u, G.IsNClique k u := by simpa [CliqueFree] using h
    exact hu.card_eq ▸ hu.isClique.card_le_cliqueNum
  · intro hk hfree
    obtain ⟨u, hu⟩ := G.exists_isNClique_cliqueNum
    exact (hfree.mono hk) u hu

private theorem isGraphRamsey_iff (s t n : ℕ) :
    IsGraphRamsey n s t ↔
      ∀ G : SimpleGraph (Fin n), s ≤ G.cliqueNum ∨ t ≤ G.indepNum := by
  classical
  simp only [IsGraphRamsey, not_and_or, not_cliqueFree_iff_le_cliqueNum, cliqueNum_compl]

/-- The classical Ramsey number is the threshold for the clique and independence numbers. -/
theorem classicalRamsey_le_iff (s t n : ℕ) :
    classicalRamsey s t ≤ n ↔
      ∀ G : SimpleGraph (Fin n), s ≤ G.cliqueNum ∨ t ≤ G.indepNum := by
  have hne : {m : ℕ | IsGraphRamsey m s t}.Nonempty := by
    refine ⟨(s + t).choose s, (isGraphRamsey_iff s t _).2 fun G => ?_⟩
    by_cases hs : s ≤ G.cliqueNum
    · exact Or.inl hs
    · exact Or.inr ((Nat.le_succ t).trans
        (indepNum_ge_of_cliqueNum_le G (by omega : G.cliqueNum ≤ s) (by simp)))
  rw [classicalRamsey_eq_sInf, ← isGraphRamsey_iff]
  constructor
  · intro h
    induction n, h using Nat.le_induction with
    | base => exact Nat.sInf_mem hne
    | succ m _ ih => exact IsGraphRamsey.succ m s t ih
  · intro hn
    exact Nat.sInf_le (s := {m : ℕ | IsGraphRamsey m s t}) hn

/-- The finite Ramsey threshold applies on any finite vertex type, including induced subgraphs. -/
theorem cliqueNum_or_indepNum_of_classicalRamsey_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : ℕ} (hn : classicalRamsey s t ≤ Fintype.card V) :
    s ≤ G.cliqueNum ∨ t ≤ G.indepNum := by
  classical
  let e := (Fintype.equivFin V).symm.toEmbedding
  let f := Embedding.comap e G
  have h := (classicalRamsey_le_iff s t _).1 hn (G.comap e)
  rw [← cliqueNum_compl] at h ⊢
  simp only [← not_cliqueFree_iff_le_cliqueNum] at h ⊢
  exact h.imp (mt (CliqueFree.comap f.isContained))
    (mt (CliqueFree.comap (Embedding.complEquiv f).isContained))

/-- A graph whose clique and independence numbers are at most `K` gives `f(n) ≥ n/K²`. -/
theorem div_sq_le_maxChromaticCliqueRatio_of_graph {n : ℕ} (G : SimpleGraph (Fin n)) {K : ℝ}
    (hω : (G.cliqueNum : ℝ) ≤ K) (hα : (G.indepNum : ℝ) ≤ K) :
    (n : ℝ) / K ^ 2 ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  classical
  refine le_trans ?_ (le_ciSup (f := fun H : SimpleGraph (Fin n) ↦
    (H.chromaticNumber.toNat : ℝ) / H.cliqueNum) (Set.finite_range _).bddAbove G)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_div]
    positivity
  have hωnat : 1 ≤ G.cliqueNum := (not_cliqueFree_iff_le_cliqueNum G 1).1 fun h =>
    (cliqueFree_one.mp h).false (⟨0, hn⟩ : Fin n)
  have hωpos : 0 < (G.cliqueNum : ℝ) := by exact_mod_cast hωnat
  have hK : 0 < K := hωpos.trans_le hω
  have hcard : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * G.indepNum := by
    exact_mod_cast (show n ≤ G.chromaticNumber.toNat * G.indepNum by
      simpa using card_le_chromaticNumber_mul_indepNum G)
  apply (div_le_div_iff₀ (sq_pos_of_pos hK) hωpos).2
  calc (n : ℝ) * G.cliqueNum ≤ ((G.chromaticNumber.toNat : ℝ) * G.indepNum) * G.cliqueNum := by
         gcongr
       _ ≤ (G.chromaticNumber.toNat : ℝ) * K * K := by gcongr
       _ = _ := by ring

/-- Below the diagonal Ramsey threshold there is a graph with both parameters at most `k`. -/
theorem div_sq_le_maxChromaticCliqueRatio_of_lt_diagonalRamsey {n k : ℕ}
    (hn : n < diagonalRamsey (k + 1)) :
    (n : ℝ) / (k : ℝ) ^ 2 ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  have h := mt (classicalRamsey_le_iff (k + 1) (k + 1) n).2 (not_le_of_gt hn)
  simp only [not_forall, not_or, not_le, Nat.lt_succ_iff] at h
  obtain ⟨G, hω, hα⟩ := h
  exact div_sq_le_maxChromaticCliqueRatio_of_graph G (by exact_mod_cast hω) (by exact_mod_cast hα)

end ErdosSwarm.Erdos627
