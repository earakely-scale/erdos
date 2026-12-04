import ErdosSwarm.Erdos627
import FormalConjectures.Wikipedia.RamseyNumbers

/-!
# Finite Ramsey thresholds for Erdős Problem 627

At and above `R(s,t)`, every graph has a clique of size `s` or an independent
set of size `t`. Below `R(a+1,b+1)`, a graph avoiding both gives the lower
bound `f(n) ≥ n/(ab)` for the maximum chromatic-to-clique ratio.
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

private lemma ratio_le_maxChromaticCliqueRatio {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.chromaticNumber.toNat : ℝ) / G.cliqueNum ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  classical
  exact le_ciSup (f := fun H : SimpleGraph (Fin n) ↦
    (H.chromaticNumber.toNat : ℝ) / H.cliqueNum) (Set.finite_range _).bddAbove G

private lemma maxChromaticCliqueRatio_nonneg (n : ℕ) :
    0 ≤ _root_.Erdos627.maxChromaticCliqueRatio n :=
  le_trans (by positivity) (ratio_le_maxChromaticCliqueRatio (⊥ : SimpleGraph (Fin n)))

/-- A graph with clique number at most `A` and independence number at most `B`
gives `n ≤ f(n) · (AB)`. The multiplicative form also holds at zero. -/
theorem card_le_maxChromaticCliqueRatio_mul_of_graph {n : ℕ} (G : SimpleGraph (Fin n)) {A B : ℝ}
    (hω : (G.cliqueNum : ℝ) ≤ A) (hα : (G.indepNum : ℝ) ≤ B) :
    (n : ℝ) ≤ _root_.Erdos627.maxChromaticCliqueRatio n * (A * B) := by
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans hω
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans hα
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.cast_zero] using mul_nonneg (maxChromaticCliqueRatio_nonneg 0) (mul_nonneg hA hB)
  have hωnat : 1 ≤ G.cliqueNum := (not_cliqueFree_iff_le_cliqueNum G 1).1 fun h =>
    (cliqueFree_one.mp h).false (⟨0, hn⟩ : Fin n)
  have hωpos : 0 < (G.cliqueNum : ℝ) := by exact_mod_cast hωnat
  calc
    (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * G.indepNum := by
      exact_mod_cast (show n ≤ G.chromaticNumber.toNat * G.indepNum by
        simpa using card_le_chromaticNumber_mul_indepNum G)
    _ = (G.chromaticNumber.toNat : ℝ) / G.cliqueNum * (G.cliqueNum * (G.indepNum : ℝ)) := by
      field_simp
    _ ≤ _ := mul_le_mul (ratio_le_maxChromaticCliqueRatio G)
      (mul_le_mul hω hα (Nat.cast_nonneg _) hA) (by positivity)
      (maxChromaticCliqueRatio_nonneg n)

/-- A graph whose clique and independence numbers are at most `K` gives `f(n) ≥ n/K²`. -/
theorem div_sq_le_maxChromaticCliqueRatio_of_graph {n : ℕ} (G : SimpleGraph (Fin n)) {K : ℝ}
    (hω : (G.cliqueNum : ℝ) ≤ K) (hα : (G.indepNum : ℝ) ≤ K) :
    (n : ℝ) / K ^ 2 ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  exact div_le_of_le_mul₀ (sq_nonneg K) (maxChromaticCliqueRatio_nonneg n)
    (by simpa only [sq] using card_le_maxChromaticCliqueRatio_mul_of_graph G hω hα)

/-- Below the off-diagonal Ramsey threshold there is a graph with clique number at most `a`
and independence number at most `b`, so `n ≤ f(n) · (ab)`. -/
theorem card_le_maxChromaticCliqueRatio_mul_of_lt_classicalRamsey {n a b : ℕ}
    (hn : n < classicalRamsey (a + 1) (b + 1)) :
    (n : ℝ) ≤ _root_.Erdos627.maxChromaticCliqueRatio n * ((a : ℝ) * b) := by
  have h := mt (classicalRamsey_le_iff (a + 1) (b + 1) n).2 (not_le_of_gt hn)
  simp only [not_forall, not_or, not_le, Nat.lt_succ_iff] at h
  obtain ⟨G, hω, hα⟩ := h
  exact card_le_maxChromaticCliqueRatio_mul_of_graph G (by exact_mod_cast hω) (by exact_mod_cast hα)

/-- Below `R(a+1,b+1)` the maximum chromatic-to-clique ratio is at least `n/(ab)`. -/
theorem div_mul_le_maxChromaticCliqueRatio_of_lt_classicalRamsey {n a b : ℕ}
    (hn : n < classicalRamsey (a + 1) (b + 1)) :
    (n : ℝ) / ((a : ℝ) * b) ≤ _root_.Erdos627.maxChromaticCliqueRatio n :=
  div_le_of_le_mul₀ (by positivity) (maxChromaticCliqueRatio_nonneg n)
    (card_le_maxChromaticCliqueRatio_mul_of_lt_classicalRamsey hn)

/-- Below the diagonal Ramsey threshold there is a graph with both parameters at most `k`. -/
theorem div_sq_le_maxChromaticCliqueRatio_of_lt_diagonalRamsey {n k : ℕ}
    (hn : n < diagonalRamsey (k + 1)) :
    (n : ℝ) / (k : ℝ) ^ 2 ≤ _root_.Erdos627.maxChromaticCliqueRatio n := by
  simpa only [sq] using div_mul_le_maxChromaticCliqueRatio_of_lt_classicalRamsey hn

end ErdosSwarm.Erdos627
